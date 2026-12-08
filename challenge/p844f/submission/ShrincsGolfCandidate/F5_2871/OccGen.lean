import Lean
import ShrincsGolfCandidate.F5_2871.OccBridge

/-!
# F5_2871 Pure-Lean Untrusted Witness Elaborator (`f5Fixture`)

Computes packed 832-bit `Nat` arrays at elaboration time (cached in `IO.Ref`) using
704-bit and 512-bit lane-packed GMP arithmetic, and splices raw `Nat` literals into
`OccGlobals` / `OccReplay*` so the Lean kernel only verifies `fastKernelG`, `fastKernelGL`,
`fastTranspose`, `streamI`, `rootRowOK`, and `rowMaxOK`.
-/

namespace ShrincsGolfCandidate.F5_2871.OccGen

open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.F5_2871.OccLocalTables
open ShrincsGolfCandidate.F5_2871.OccDP

section WitnessGen
open Lean Meta Elab Term

private def mask256 : Nat := 2 ^ 256 - 1

private def reencFast (src n x : Nat) : Nat := Id.run do
  let mut r := x
  let mut out := 0
  for j in [0 : n] do
    let cell := r &&& mask256
    if cell != 0 then
      out := out + (cell <<< (832 * j))
    r := r >>> src
  return out

private def pack704 (n : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut out := 0
  for j in [0 : n] do
    let v := f j
    if v != 0 then
      out := out + (v <<< (704 * j))
  return out

private def pack512 (n : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut out := 0
  for j in [0 : n] do
    let v := f j
    if v != 0 then
      out := out + (v <<< (512 * j))
  return out

private def round2pack704 (x n : Nat) : Nat :=
  let u := Fast.ones 704 n
  ((x + (unit * unit - 1) * u) >>> 448) &&& (mask256 * u)

private def buildRawBins (d qMax : Nat) : Mat :=
  tab (qMax + 1) fun n => tab (n + 1) fun k => bin d n k

private def buildRowGL704 (is0 : Bool) (b16 : Mat) (p704 : Vec) (z m : Nat) : Nat :=
  if m ≤ 6 then
    let aLen := z - m + 1
    let bm := b16.getD m #[]
    let bzm := b16.getD (z - m) #[]
    let prod := Id.run do
      let mut acc := 0
      for v in [0 : m + 1] do
        let w := bm.getD v 0
        if w != 0 then
          let poly := pack704 aLen fun a =>
            bzm.getD a 0 * f5LocalGLHi is0 v (m - v) (z - m - a)
          acc := acc + ((w * poly) <<< (704 * v))
      return acc
    round2pack704 prod (z + 1)
  else
    let prod := (p704.getD m 0 <<< 224) * p704.getD (z - m) 0
    round2pack704 prod (z + 1)

private def transpose704to512 (z : Nat) (rows704 : Vec) : Vec := Id.run do
  let mut cols : Vec := Array.replicate (z + 1) 0
  for m in [0 : z + 1] do
    let mut r := rows704.getD m 0
    let shift := 512 * m
    for j in [0 : z + 1] do
      let cell := r &&& mask256
      if cell != 0 then
        cols := cols.set! j (cols.getD j 0 + (cell <<< shift))
      r := r >>> 704
  return cols

private structure F5Tables where
  b16 : Mat
  p704 : Vec
  a704 : Vec
  pWide : Vec
  aWide : Vec
  endsL : Vec
  endsG : Vec
  rowsG704 : Mat
  rowsGL704 : Mat
  rows0704 : Mat
  colsG512 : Mat
  colsGL512 : Mat
  cols0512 : Mat
  deriving Inhabited

private def buildF5Tables : F5Tables := Id.run do
  let qMax := Q_CUT
  let b16 := buildRawBins 16 qMax
  let b8 := buildRawBins 8 qMax
  let b2 := buildRawBins 2 qMax
  let p704 := tab (qMax + 1) fun n => pack704 (n + 1) (read b16 n)
  let a704 := tab (qMax + 1) fun n => pack704 (n + 1) (read b2 n)
  let pWide := tab (qMax + 1) fun n => Fast.widePack (n + 1) (read b16 n)
  let aWide := tab (qMax + 1) fun n => Fast.widePack (n + 1) (read b2 n)
  let endsL := tab (qMax + 1) fun m => round (sum (m + 1) fun v => read b8 m v * f5LocalGHi true m v)
  let endsG := tab (qMax + 1) fun m => round (sum (m + 1) fun v => read b16 m v * f5LocalGHi false m v)
  let wG704 := tab (qMax + 1) fun m => pack704 (m + 1) fun v => read b16 m v * f5LocalGHi false m v
  let rowsG704 := tab (qMax + 1) fun z => tab (z + 1) fun m =>
    round2pack704 (wG704.getD m 0 * p704.getD (z - m) 0) (z + 1)
  let rowsGL704 := tab (qMax + 1) fun z => tab (z + 1) fun m =>
    buildRowGL704 false b16 p704 z m
  let rows0704 := tab (qMax + 1) fun z => tab (z + 1) fun m =>
    buildRowGL704 true b16 p704 z m
  let colsG512 := tab (qMax + 1) fun z => transpose704to512 z (rowsG704.getD z #[])
  let colsGL512 := tab (qMax + 1) fun z => transpose704to512 z (rowsGL704.getD z #[])
  let cols0512 := tab (qMax + 1) fun z => transpose704to512 z (rows0704.getD z #[])
  return {
    b16, p704, a704, pWide, aWide, endsL, endsG,
    rowsG704, rowsGL704, rows0704,
    colsG512, colsGL512, cols0512
  }

private structure F5Trace where
  state : Mat
  diagonal : Mat
  temp : Mat
  sums : Vec
  deriving Inhabited

private def extractDiags512 (q : Nat) (cur : Vec) : Vec := Id.run do
  let mut ds : Vec := Array.replicate (q + 1) 0
  for i in [0 : q + 1] do
    let mut r := cur.getD i 0
    for j in [0 : i + 1] do
      let cell := r &&& mask256
      if cell != 0 then
        let b := i - j
        ds := ds.set! b (ds.getD b 0 + (cell <<< (512 * j)))
      r := r >>> 512
  return ds

private def runTrace (t : F5Tables) (q : Nat) (ends : Vec) (ks : Array Mat) : F5Trace := Id.run do
  let mut cur : Vec := tab (q + 1) fun z => pack512 (z + 1) (ends.getD · 0)
  let toWide (v : Vec) : Vec := tab (q + 1) fun z => reencFast 512 (z + 1) (v.getD z 0)
  let mut states : Mat := #[toWide cur]
  let mut diags : Mat := #[#[]]
  let mut temps : Mat := #[#[]]
  for kCols in ks do
    let ds := extractDiags512 q cur
    let ts := tab (q + 1) fun z => Id.run do
      let wRow := t.b16.getD (q - z) #[]
      let mut acc := 0
      for b in [0 : q - z + 1] do
        let w := wRow.getD b 0
        if w != 0 then
          acc := acc + w * ds.getD b 0
      return Fast.roundpack acc (Fast.ones 512 (z + 1))
    cur := tab (q + 1) fun z => Id.run do
      let c := kCols.getD z #[]
      let mut r := ts.getD z 0
      let mut acc := 0
      for j in [0 : z + 1] do
        let v := r &&& mask256
        if v != 0 then
          acc := acc + c.getD j 0 * v
        r := r >>> 512
      return Fast.roundpack acc (Fast.ones 512 (z + 1))
    diags := diags.push (tab (q + 1) fun b => reencFast 512 (q - b + 1) (ds.getD b 0))
    temps := temps.push (toWide ts)
    states := states.push (toWide cur)
  let last := states.getD ks.size #[]
  let sums := tab (q + 1) fun z => dot (z + 1) (qword (t.aWide.getD z 0)) (qword (last.getD z 0))
  return ⟨states, diags, temps, sums⟩

private def snapMain (t : F5Tables) (q : Nat) : F5Trace :=
  runTrace t q t.endsL
    #[t.colsGL512, t.colsGL512, t.colsGL512, t.colsGL512, t.colsGL512,
      t.colsG512,
      t.colsGL512, t.colsGL512, t.colsGL512, t.colsGL512, t.cols0512]

private def snapUp6 (t : F5Tables) (q : Nat) : F5Trace :=
  runTrace t q t.endsG
    #[t.colsGL512, t.colsGL512, t.colsGL512, t.colsGL512, t.cols0512]

initialize f5TableCache : IO.Ref (Option F5Tables) ← IO.mkRef none
initialize f5MainCache  : IO.Ref (Option (Nat × F5Trace)) ← IO.mkRef none
initialize f5Up6Cache   : IO.Ref (Option (Nat × F5Trace)) ← IO.mkRef none

private def getF5Tables : IO F5Tables := do
  if let some t ← f5TableCache.get then return t
  let t := buildF5Tables
  f5TableCache.set (some t)
  return t

private def getMainTrace (t : F5Tables) (q : Nat) : IO F5Trace := do
  if let some (k, v) ← f5MainCache.get then
    if k = q then return v
  let v := snapMain t q
  f5MainCache.set (some (q, v))
  return v

private def getUp6Trace (t : F5Tables) (q : Nat) : IO F5Trace := do
  if let some (k, v) ← f5Up6Cache.get then
    if k = q then return v
  let v := snapUp6 t q
  f5Up6Cache.set (some (q, v))
  return v

/-- Witness roles:
  0=p, 1=a, 2=endsL, 3=endsG,
  4=rowsG(z), 5=colsG(z), 6=rowsGL(z), 7=colsGL(z), 8=rows0(z), 9=cols0(z),
  10=mainState(q,r), 11=mainDiag(q,r), 12=mainTemp(q,r), 13=mainSums(q),
  14=upState(q,r),   15=upDiag(q,r),   16=upTemp(q,r),   17=upSums(q). -/
elab "f5Fixture " role:num index:num iteration:num : term => do
  let t ← getF5Tables
  let z := index.getNat
  let r := iteration.getNat
  unless z ≤ Q_CUT && r ≤ 11 do throwError "out-of-range f5 witness"
  let v : Vec ← match role.getNat with
    | 0  => pure t.pWide
    | 1  => pure t.aWide
    | 2  => pure #[Fast.widePack (Q_CUT + 1) (t.endsL.getD · 0)]
    | 3  => pure #[Fast.widePack (Q_CUT + 1) (t.endsG.getD · 0)]
    | 4  => pure (tab (z + 1) fun m => reencFast 704 (z + 1) ((t.rowsG704.getD z #[]).getD m 0))
    | 5  => pure (tab (z + 1) fun j => reencFast 512 (z + 1) ((t.colsG512.getD z #[]).getD j 0))
    | 6  => pure (tab (z + 1) fun m => reencFast 704 (z + 1) ((t.rowsGL704.getD z #[]).getD m 0))
    | 7  => pure (tab (z + 1) fun j => reencFast 512 (z + 1) ((t.colsGL512.getD z #[]).getD j 0))
    | 8  => pure (tab (z + 1) fun m => reencFast 704 (z + 1) ((t.rows0704.getD z #[]).getD m 0))
    | 9  => pure (tab (z + 1) fun j => reencFast 512 (z + 1) ((t.cols0512.getD z #[]).getD j 0))
    | 10 => pure ((← getMainTrace t z).state.getD r #[])
    | 11 => pure ((← getMainTrace t z).diagonal.getD r #[])
    | 12 => pure ((← getMainTrace t z).temp.getD r #[])
    | 13 => pure ((← getMainTrace t z).sums)
    | 14 => pure ((← getUp6Trace t z).state.getD r #[])
    | 15 => pure ((← getUp6Trace t z).diagonal.getD r #[])
    | 16 => pure ((← getUp6Trace t z).temp.getD r #[])
    | 17 => pure ((← getUp6Trace t z).sums)
    | _  => throwError "unknown f5 witness role"
  mkArrayLit (mkConst ``Nat) (v.toList.map mkRawNatLit)

end WitnessGen

end ShrincsGolfCandidate.F5_2871.OccGen
