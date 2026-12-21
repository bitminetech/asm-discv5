import ImportedProofs.Secp256k1Sign.InitFlagX86_64
import ImportedProofs.Secp256k1Sign.InitSetupX86_64
import ImportedProofs.Secp256k1Sign.InitCapX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

set_option maxRecDepth 36000
set_option maxHeartbeats 3500000

open Crypto.Poly1305.X86_64 (execute_append)

def shortStores (m : Arm64.Memory) (p : Val) (c : Config) :=
  (throughIPv6 m p c).write8 (p+2088) ((flag c.limitLan.toBitVec).extractLsb' 0 8)

structure Limited (s t : Cpu) (c : Config) : Prop where
  pc : t.rip = s.rip + 95
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  memory : byteView t.mem = shortStores (byteView s.mem) (s.regs.get .rbp) c
  dst : t.regs.get .rdi = s.regs.get .rbp
  entropy : t.regs.get .rsi = s.regs.get .rbx + 40
  kept : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → t.regs.get r = s.regs.get r

theorem layout_limits : limits = setup ++ capOps 128 32 16 ++ capOps 136 128 24 ++ lan := rfl

theorem limits_effect (s : Cpu) {c : Config}
    (h : LimitInput (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rbp) c)
    (live : s.ms = none) : Limited s (execute limits s) c := by
  rw [layout_limits,execute_append,execute_append,execute_append]
  let t := execute setup s
  let u := execute (capOps 128 32 16) t
  let v := execute (capOps 136 128 24) u
  obtain ⟨tpc,tl,tf,tm,td,tr⟩ := setup_effect s h live
  have tx : t.regs.get .rbx = s.regs.get .rbx := tr .rbx (by decide) (by decide)
  have ld4 : (byteView t.mem).read64 (t.regs.get .rbx + 128) = c.subnet4.toBitVec := by
    rw [tx,show byteView t.mem = _ from tm]
    exact h.afterTable.config.loaded.subnet4
  obtain ⟨upc,ul,uf,um,ur⟩ := cap_effect t 128 32 16 _ tl ld4 rfl
  have ud : u.regs.get .rdi = s.regs.get .rbp + 2056 := (ur .rdi (by decide) (by decide)).trans td
  have ux : u.regs.get .rbx = s.regs.get .rbx := (ur .rbx (by decide) (by decide)).trans tx
  have uMem : byteView u.mem = throughIPv4 (byteView s.mem) (s.regs.get .rbp) c := by
    rw [show byteView u.mem = _ from um,show byteView t.mem = _ from tm,
      show t.regs.get .rdi = _ from td,BitVec.add_assoc]
    rfl
  have ld6 : (byteView u.mem).read64 (u.regs.get .rbx + 136) = c.subnet6.toBitVec := by
    rw [ux,uMem]
    exact h.afterIPv4.config.loaded.subnet6
  obtain ⟨vpc,vl,vf,vm,vr⟩ := cap_effect u 136 128 24 _ ul ld6 rfl
  have vd : v.regs.get .rdi = s.regs.get .rbp + 2056 := (vr .rdi (by decide) (by decide)).trans ud
  have vx : v.regs.get .rbx = s.regs.get .rbx := (vr .rbx (by decide) (by decide)).trans ux
  have vMem : byteView v.mem = throughIPv6 (byteView s.mem) (s.regs.get .rbp) c := by
    rw [show byteView v.mem = _ from vm,uMem,ud,BitVec.add_assoc]
    rfl
  have ldf : (byteView v.mem).read64 (v.regs.get .rbx + 144#64) = c.limitLan.toBitVec := by
    rw [vx,vMem]
    exact h.afterIPv6.config.loaded.limitLan
  obtain ⟨pc,ok,df,mem,dst,entropy,kept⟩ := lan_effect v _ vl ldf
  refine ⟨?_,ok,df.trans (vf.trans (uf.trans tf)),?_,?_,?_,?_⟩
  · change (execute lan v).rip = _
    rw [pc,show v.rip = _ from vpc,show u.rip = _ from upc,show t.rip = _ from tpc]
    simp [BitVec.add_assoc]
  · rw [vMem,vd,BitVec.add_assoc] at mem
    exact mem
  · exact dst.trans ((vr .rbp (by decide) (by decide)).trans
      ((ur .rbp (by decide) (by decide)).trans (tr .rbp (by decide) (by decide))))
  · rw [vx] at entropy
    exact entropy
  · intro r a b d e
    exact (kept r d e).trans ((vr r a b).trans ((ur r a b).trans (tr r a d)))

end Discv5.Init.X86_64
