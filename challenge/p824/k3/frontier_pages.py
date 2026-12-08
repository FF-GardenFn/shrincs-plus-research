"""python3 -B work/frontier_pages.py: render the Markdown report to exactly three A4 pages."""
from pathlib import Path
import re
from print_report import render,H,W

def main():
    file=Path(__file__).with_name('REPORT-FRONTIER.md')
    pages=re.split(r'<div[^\n]*break-after[^\n]*></div>',file.read_text())
    assert len(pages)==3
    objects=[b'',b''];ids=[]
    def obj(data):
        objects.append(data);return len(objects)
    normal=obj(b'<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>')
    bold=obj(b'<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold >>')
    for n,page in enumerate(pages,1):
        for tenth in range(112,94,-1):
            bottom,stream=render(page,n,tenth/10)
            if bottom>=34:break
        else:raise ValueError(f'page {n} overflows')
        stream=stream.replace(b'REFERENCE ROW 2822',b'SEED-TREE FRONTIER').replace(
            b'Reference bounds and design estimates; exact witnesses in the accompanying Python scripts.',
            b'Ideal-model coverage audit. Exact integer witnesses and run instructions accompany the report.')
        content=obj(f'<< /Length {len(stream)} >>\nstream\n'.encode()+stream+b'\nendstream')
        ids.append(obj((f'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {W} {H}] /Resources '
                    f'<< /Font << /F1 {normal} 0 R /F2 {bold} 0 R >> >> /Contents {content} 0 R >>').encode()))
    objects[0]=b'<< /Type /Catalog /Pages 2 0 R >>'
    objects[1]=('<< /Type /Pages /Count 3 /Kids ['+' '.join(f'{i} 0 R' for i in ids)+'] >>').encode()
    pdf=bytearray(b'%PDF-1.4\n');offset=[0]
    for i,data in enumerate(objects,1):
        offset.append(len(pdf));pdf.extend(f'{i} 0 obj\n'.encode()+data+b'\nendobj\n')
    start=len(pdf);pdf.extend(f'xref\n0 {len(offset)}\n0000000000 65535 f \n'.encode())
    pdf.extend(b''.join(f'{x:010d} 00000 n \n'.encode() for x in offset[1:]))
    pdf.extend(f'trailer\n<< /Size {len(offset)} /Root 1 0 R >>\nstartxref\n{start}\n%%EOF\n'.encode())
    file.with_suffix('.pdf').write_bytes(pdf)
    print('REPORT-FRONTIER.pdf: 3 A4 pages')
if __name__=='__main__':main()
