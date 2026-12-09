"""Complete offline reproduction, sequentially in this one Python process."""
import sys
sys.dont_write_bytecode=True
import hashlib
import json
import resource
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from time import perf_counter, process_time
import model, forests, round_check, search, evidence, report

ROOT=Path(__file__).resolve().parent


def main():
    blocks=[]
    def phase(label,fn):
        out=StringIO()
        start=process_time()
        with redirect_stdout(out):
            fn()
        blocks.append(label+'\n'+out.getvalue().rstrip())
        print(f'{label}: OK ({process_time()-start:.2f} CPU s)',flush=True)
    start=perf_counter()
    phase('Calibration',model.calibration)
    phase('Round coverage',round_check.check)
    def forest_check():
        f=forests.roundforest(40)
        law=dict(forests.shape_counts(17,13))
        print(f'CHECKED rounded indexed forest example: {f.count} nodes, {f.verify} verify, {f.build} build, {f.trials:.6f} mean message draws.')
        print(f'CHECKED PORS control: Pr[I<=151]={law[151]/model.comb(1<<17,13):.9f}')
        assert (f.count,f.verify,f.build)==(54,528,637183)
    phase('Forest costs',forest_check)
    def grids():
        for f in search.TYPES:
            data=search.search(f)
            (ROOT/(f+'.json')).write_text(json.dumps(data,indent=1)+'\n')
            search.summarize(f,data)
    phase('Family search',grids)
    def checks():
        evidence.sources()
        evidence.validate()
        evidence.ablations()
    phase('Independent recount and matched changes',checks)
    phase('Report',report.render)
    (ROOT/'results.txt').write_text('\n\n'.join(blocks)+'\n')
    for name in ('results.txt','REPORT.md'):
        print(name+' SHA256 '+hashlib.sha256((ROOT/name).read_bytes()).hexdigest())
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    mb=rss/(1024**2 if sys.platform=='darwin' else 1024)
    print(f'Total {perf_counter()-start:.2f} wall s; peak resident {mb:.1f} MiB.')


if __name__=='__main__':
    main()
