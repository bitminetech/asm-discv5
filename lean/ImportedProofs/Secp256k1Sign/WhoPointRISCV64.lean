import ImportedProofs.Secp256k1Sign.WhoScalarRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Init.RISCV64.KeyCall (CallIn)
open Discv5.Reseed.RISCV64 (saveLocations NativeABI VirtualState)
open Discv5.PacketEncode.RISCV64 (ramView translation)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s u v : CPU} {i : Input} {j : Nat} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}

theorem DrawKey.after (h : DrawKey l s i j u) (start : RegistersAgree m u)
    (stop : RegistersAgree n v) (abi : NativeABI m n) :
    Active s i j v ∧ v.pc = s.pc + 82 := by
  obtain ⟨pc,sp,keep⟩ := abi
  have stable (r : Reg) (b : Nat) (hr : (r,b) ∈ saveLocations) (nz : r ≠ 0) :
      v.reg r = u.reg r :=
    Option.some.inj ((stop.gprs r).symm.trans ((keep (r,b) hr nz).trans (start.gprs r)))
  refine ⟨⟨?_,(stable 9 16 (by decide) (by decide)).trans h.slot,
    (stable 18 24 (by decide) (by decide)).trans h.state,
    (stable 21 48 (by decide) (by decide)).trans h.challenge,
    (stable 26 88 (by decide) (by decide)).trans h.work⟩,?_⟩
  · exact (Option.some.inj ((stop.gprs 2).symm.trans (sp.trans (start.gprs 2)))).trans h.stack
  · exact (Option.some.inj (stop.pc.symm.trans (pc.trans (start.gprs 1)))).trans h.back

theorem PointCall.sample {base policy held owned stack} {c : CallIn base policy}
    (h : PointCall l s i j c.cpu) (eff : Sample.key.Effect i held stack (ramView p m) (ramView p n))
    (stop : VirtualState (translation p held owned) n v) (mem : c.cpu.mem = v.mem)
    (seen : ∀ b < 32, held (i.layout.scratch.base + 13096 + BitVec.ofNat 64 b)) :
    Init.RISCV64.KeyCall.Input c (keyContext i) := by
  apply eff.to_key
  intro b hb
  rw [mem,h.secret]
  exact (stop.ram _ (seen b hb)).symm

end Discv5.OnWhoareyou.RISCV64
