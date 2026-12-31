#[derive(Clone, Copy)]
pub struct Term {
    a_changed: bool,
    a_fixed: bool,
    h: u8,
    x: u8,
    w: u8,
    m: u8,
    k: u8,
    coefficient: i64,
}
include!("terms.rs");

fn binomial(n: u8, k: u8) -> i64 {
    (0..k).fold(1,|p,j|p*i64::from(n-j)/i64::from(j+1))
}
fn main() {
    use std::collections::BTreeMap;
    for (count,terms) in [(8,&ROW_8[..]),(9,&ROW_9[..]),(10,&ROW_10[..])] {
        let mut out=BTreeMap::<[u8;7],i64>::new();
        for t in terms {
            for i in 0..=t.h/2 {
                let p=[u8::from(t.a_changed),u8::from(t.a_fixed), t.h%2,t.x+2*i,t.w,t.m,t.k];
                *out.entry(p).or_default() += t.coefficient*binomial(t.h/2,i)*(-1_i64).pow(u32::from(i));
            }
        }
        out.retain(|_,v| *v!=0);
        eprintln!("{count} parts: {} expanded terms, {} remaining",terms.len(),out.len());
        println!("pub const HIGH_ROW_{count}: [Term; {}] = [",out.len());
        for ([u,v,h,x,w,m,k],c) in out {
            println!("Term {{a_changed:{u}!=0,a_fixed:{v}!=0,h:{h},x:{x},w:{w},m:{m},k:{k},coefficient:{c}}},");
        }
        println!("];");
    }
}
