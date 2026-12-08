"""Stage the two whole-image master refinements from the pinned WCT5 source. No checker receipt."""
import argparse,json,re,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN,originals
from source import get,sha,decl
N='ShrincsGolfCandidate.WctCompact';M='ShrincsGolfCandidate.Wct5.Machine'
def once(s,old,new):
    assert s.count(old)==1,(old,s.count(old));return s.replace(old,new)
def top(s,name,hole,length):
    k='def '+name+'TopCode : List (BitVec 32) := [';i=s.index(k);j=s.index('\n]',i)+2;v=s[i:j];words=list(re.finditer(r'0x[0-9a-f]{8}#32',v))
    assert len(words)==length and int(words[hole].group()[2:10],16)==originals()[name][hole]
    raw=(LOCAL/'images'/(name+'.code')).read_bytes();rep='0x%08x#32'%int.from_bytes(raw[4*hole:4*hole+4],'little')
    m=words[hole];s=s[:i]+v[:m.start()]+rep+v[m.end():]+s[j:]
    return once(s,'('+name+'Code.drop 0).take '+str(length),'('+N+'.'+name+'.code.drop 0).take '+str(length))
def specialize_ver_tree(s):
    # All 148 words and the two call destinations are unchanged in the new ROM.
    s='import '+N+'.Routines\n'+s.replace(M+'.VerTree',M+'.CompactVerTree')
    s=re.sub(r'\bverifyImage\b',N+'.verify',s)
    s=once(s,'(verifyCode.drop 186).take 148','('+N+'.verify.code.drop 186).take 148')
    return s.replace('codeAt_readSigNode_verify',N+'.vr_routine_read').replace('codeAt_runChain_verify',N+'.vr_routine_chain')
def specialize_sign(s):
    s='import '+N+'.Routines\nimport '+N+'.Handoff\nimport '+N+'.Submission\n'+s
    s=s.replace(M+'.SignProof',M+'.CompactSignProof');s=top(s,'sign',206,207)
    s=re.sub(r'\bsignImage\b',N+'.sign',s);s=re.sub(r'\bsubmission\b',N+'.compactSubmission',s)
    for old,to in [('buildTreeLayout_sign','sg_tree_layout'),('codeAt_buildWctCnt_sign','sg_routine_count'),('codeAt_wctUnrank_sign','sg_routine_unrank'),('codeAt_decodeWots_sign','sg_routine_wots')]:
        assert old in s;s=s.replace(old,N+'.'+to)
    s=once(s,'  have hecallOk_code : signTopCode[206]? = some 0x00000073#32 := rfl\n','')
    # The original full signature remains in the ideal program; only the terminal output is packed.
    a,t=s.split('private theorem sign_simRun_aux',1);s=a+'private theorem sign_simRun_aux'+t.replace('some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut','some (readBuffer t LAYOUT_SIG 3598) else none) = idealOut.map '+N+'.pack').replace('some (readBuffer e.state LAYOUT_SIG S_BYTES) else none) = idealOut','some (readBuffer e.state LAYOUT_SIG 3598) else none) = idealOut.map '+N+'.pack')
    s=once(s,'readOutput '+N+'.compactSubmission.sizes '+N+'.compactSubmission.layout .sign s = readBuffer s LAYOUT_SIG S_BYTES','readOutput '+N+'.compactSubmission.sizes '+N+'.compactSubmission.layout .sign s = readBuffer s LAYOUT_SIG 3598')
    s=once(s,'      evalWithAnswerFn h (signIdeal input) := by','      (evalWithAnswerFn h (signIdeal input)).map '+N+'.pack := by')
    for k in (12100000000,12050000000,11700000000,26000000000,23000000000):s=s.replace(str(k),str(k+11))
    s=once(s,'SimRun.bind hHtRun\n              (m₂ := 2)','SimRun.bind hHtRun\n              (m₂ := 13)')
    s=once(s,'c.cycles ≤ 2)\n              (fun s11','c.cycles ≤ 13)\n              (fun s11')
    s=once(s,'(signFail_simRun s11 hmatch11).conseq (m₂ := 2) le_rfl','(signFail_simRun s11 hmatch11).conseq (m₂ := 13) (by decide)')
    i=s.index('                refine (SimRun.of_steps_val (some (encodeSig p)) hstOk)');j=s.index(')))).conseq',i)
    s=s[:i]+'''                have hadapter := NS.sg_from_halt_pc s12 hpc12
                have hfull : Steps NS.sign s11 13 13 (NS.sg11 s12) := hstOk.trans hadapter
                have h5 : s12.getReg .x5 = 1#64 := by simp [s12, sgSymOk.res, RegFile.get, E.eval]
                have h10 : s12.getReg .x10 = 0#64 := by simp [s12, sgSymOk.res, RegFile.get, E.eval]
                refine (SimRun.of_steps_val (some (encodeSig p)) hfull).conseq le_rfl ?_
                rintro t res c ⟨rfl, rfl, rfl⟩ _
                obtain ⟨halt, x5, x10⟩ := NS.sg_halt s12
                refine ⟨halt, x5.trans h5, ?_, by dsimp; omega⟩
                rw [x10,h10,if_pos rfl]
                change some (readBuffer (NS.sg11 s12) 80 3598)=some (NS.pack (encodeSig p))
                rw [NS.sg_abi_read]
                exact congrArg (fun y => some (NS.pack y)) hrb'''.replace('NS.',N+'.')+s[j:]
    return s
def state_fields(orig):
    defs=[]
    for n,dest in [('initialState_verify_sig_r','core_nonce'),('initialState_verify_ctrFts','core_fts'),('initialState_verify_ctrHt_byte','core_ht')]:
        s=decl(orig,n);s=once(s,'private theorem '+n+' (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)','private theorem '+dest+' (s : MachineState) (sig : Bytes S_BYTES)\n    (sigBytes : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i))=sig.extractLsb\' (8*i) 8)')
        s=s.replace('(initialState submission .verify (msg, pk, sig))','s').replace('initialState_verify_sigBytes msg pk sig','sigBytes')
        defs.append(s)
    return ''.join(defs)
def specialize_verify(orig):
    s=orig.replace('import '+M+'.VerTree','import '+N+'.TreeCore').replace('open '+M+'.VerTree','open '+M+'.CompactVerTree')
    s='import '+N+'.Loader\nimport '+N+'.Routines\n'+s.replace(M+'.VerifyProof',M+'.CompactVerifyProof')
    s=top(s,'verify',0,186)
    i=s.index('private theorem initialState_verify_eq');j=s.index('/-! =================',i);s=s[:i]+state_fields(orig)+s[j:]
    s=once(s,'(verifyTopCode.drop 0).take 2','[0x000012b7#32, 0xe4b28293#32]')
    for old,to in [('codeAt_buildWctCnt_verify','vr_routine_count'),('codeAt_wctUnrank_verify','vr_routine_unrank'),('codeAt_decodeWots_verify','vr_routine_wots')]:
        assert old in s;s=s.replace(old,N+'.'+to)
    s=once(s,'    (hpc₀ : s₀.pc = 0x1000#64)','    (hpc₀ : s₀.pc = 4100#64) (hs₀x5 : s₀.getReg .x5=4096#64)')
    i=s.index('  have hsubPad0 : CodeAt verifyImage');j=s.index('  have hsubPad1',i);s=s[:i]+s[j:]
    i=s.index('  have hstPad0 : Steps verifyImage');j=s.index('  have hfLbuPad',i)
    s=s[:i]+'''  let s1 := (s₀.setReg .x5 3659#64).setPC 4104#64
  have hstPad0 : Steps verifyImage s₀ 1 1 s1 := NS.vr_first_addi s₀ hpc₀ hs₀x5
  have hregs1 : RegsPreserved [.x5] s₀ s1 := by
    intro r hr
    cases r <;> first | rfl | simp at hr
  have hmem1 : ∀ a, s1.getMem a=s₀.getMem a := fun _ => rfl
  have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := rfl
  have hs1_x5 : s1.getReg .x5=0xe4b#64 := rfl
'''.replace('NS.',N+'.')+s[j:]
    s=once(s,'hPadSteps : Steps verifyImage s₀ 5 5','hPadSteps : Steps verifyImage s₀ 4 4');s=once(s,'hPreHM : Steps verifyImage s₀ 30 30','hPreHM : Steps verifyImage s₀ 29 29')
    i=s.index('private theorem verify_simRun_aux');j=s.index('/-- Master `SimRun` for the complete',i)
    s=s[:i]+'private def CORE_CYCLES : Nat := 460465\n\n'+s[i:j].replace('C_LIMIT','CORE_CYCLES')+s[j:]
    i=s.index('private theorem verify_simRun (');j=s.index('/-- Master exact lockstep',i)
    s=s[:i]+'''private def expandedInput (input : Input NS.compactSubmission.sizes .verify) :
    Message × PublicKey × Bytes S_BYTES := (input.1,input.2.1,NS.expand input.2.2)

private theorem verify_simRun (msg : Message) (pk : PublicKey) (x : Bytes 3598) :
    SimRun verifyImage (initialState NS.compactSubmission .verify (msg,pk,x))
      (verifyIdeal (msg,pk,NS.expand x)) 80360
      (fun t out cost => fetch verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧
        (if t.getReg .x10=0#64 then some () else none)=out ∧ cost.cycles+1≤460480) := by
  let s := initialState NS.compactSubmission .verify (msg,pk,x)
  have pre : Steps verifyImage s 15 15 (NS.vr15 s) := NS.vr_from_entry s (NS.load_pc msg pk x)
  obtain ⟨pc,x5,sp,sbytes⟩ := NS.vr_before_word_one msg pk x
  obtain ⟨pwords,mwords⟩ := NS.vr_key_message msg pk x
  have hsig : ∀ i<S_BYTES, (NS.vr15 s).getByte (BitVec.ofNat 64 (LAYOUT_SIG+i))=
      (NS.expand x).extractLsb' (8*i) 8 := sbytes
  have core := verify_simRun_aux msg pk (NS.expand x) (NS.vr15 s) pc x5 sp hsig pwords mwords
    (fun _ hd => core_fts _ _ hsig hd) (fun _ hd => core_nonce _ _ hsig hd)
    (fun _ hd => core_ht _ _ hsig hd)
  refine (SimRun.steps_then pre core).conseq (by decide) ?_
  rintro t out c ⟨c',⟨hf,h5,hout,hcy⟩,_,rfl⟩ _
  exact ⟨hf,h5,hout,by simp only [ExecCost.add,CORE_CYCLES] at hcy ⊢; omega⟩

'''.replace('NS.',N+'.')+s[j:]
    i=s.index('/-- Master exact lockstep');x=s[i:]
    x=x.replace('verifyIdeal input','verifyIdeal (expandedInput input)').replace('80345 + 1','80360 + 1').replace('e.cycles ≤ C_LIMIT','e.cycles ≤ 460480').replace('VerificationCycles 719800','VerificationCycles 460480')
    lo=x.index('private theorem idealProgram_verify');hi=x.index('theorem verify_output',lo);x=x[:lo]+x[hi:]
    x=x.replace('calls h (idealProgram .verify input)','calls h (verifyIdeal (expandedInput input))').replace(', idealProgram_verify]',']').replace('compBlocks_verifyIdeal_le h input','compBlocks_verifyIdeal_le h (expandedInput input)').replace('    verify_blocks_le','    (by decide)')
    s=s[:i]+x
    s=re.sub(r'\bverifyImage\b',N+'.verify',s)
    s=re.sub(r'\bsubmission\b',N+'.compactSubmission',s)
    return s
def build():
    assert sha(ARCH.read_bytes())==PIN
    with tarfile.open(ARCH) as t:v0,v1,s=[get(t,'Wct5/Machine/'+f+'.lean').decode() for f in ('VerTree','VerifyProof','SignProof')]
    files={'TreeCore':specialize_ver_tree(v0),'VerifyCore':specialize_verify(v1),'SignCore':specialize_sign(s)}
    for k,x in files.items():
        assert not re.search(r'\b(sorry|admit|axiom)\b',x),(k,'unexpected placeholder')
    return files,{'official_checker':False,'whole_modules_elaborated':False,'originals':dict(zip(('VerTree','VerifyProof','SignProof'),[sha(x.encode()) for x in (v0,v1,s)])),'source_staged':{k:{'sha256':sha(v.encode()),'lines':len(v.splitlines())} for k,v in files.items()},'scope':'Rebased original three master modules with the real changed images, symbolic top arrays, helper witnesses, exact input and output joins and numerical bounds. Source material for a full dependency build, not a kernel receipt for these modules.'}
def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=ROOT/'.cache/wct-master');p.add_argument('--receipt',type=Path);a=p.parse_args()
    files,r=build();a.out.mkdir(parents=True,exist_ok=True)
    for k,x in files.items():(a.out/(k+'.lean')).write_text(x)
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'staged_modules':list(files),'elaborated':False}))
if __name__=='__main__':main()
