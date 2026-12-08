"""Reproduce k2 from the exported sources (Python 3.10+, C++17 compiler)."""
from pathlib import Path
import subprocess,sys
W=Path(__file__).resolve().parent
for script,log in [
    ('calibrate','calibration'),('k2_check','check'),('k2_ledger','ledger'),
    ('k2_grid','grid'),('k2_opt','opt'),('k2_mixed','mixed'),
    ('k2_fixed','fixed'),('k2_maps','maps'),('k2_catalog','catalog'),
    ('k2_front','front'),('k2_ratetips','ratetips'),('k2_summary','summary'),('k2_audit','audit')]:
    print(script,flush=True)
    with (W/('k2-'+log+'.txt')).open('w') as f:
        subprocess.run([sys.executable,'-u',str(W/(script+'.py'))],stdout=f,check=True)
