import ImportedProofs.Secp256k1Sign.DatagramFields
import ImportedProofs.Secp256k1Sign.DatagramClearRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def normalized (s : CPU) :=
  let t := applyArgs familyTest s
  if familyWord s = 4#64 then applyArgs clear t else t

theorem normalize_effect (s : CPU) (base : Word) (pc : s.pc = base+48) :
    let t := normalized s
    t.pc = base+66 ∧ t.mem = normalize s.mem (s.reg 26) ∧
      t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 26 = s.reg 26 := by
  obtain ⟨ip,m,sp,ev,_,_,scratch⟩ := family_effect s base pc
  dsimp only [normalized,normalize]
  change _ = _ ∧ _ = (if familyWord s = 4#64 then _ else _) ∧ _
  split
  · rename_i four
    rw [if_pos four] at ip
    obtain ⟨next,stack,event,ctx,mem⟩ := clear_effect (applyArgs familyTest s)
    rw [ip,BitVec.add_assoc] at next
    rw [scratch,m] at mem
    exact ⟨next,mem,stack.trans sp,event.trans ev,ctx.trans scratch⟩
  · rename_i other
    rw [if_neg other] at ip
    exact ⟨ip,m,sp,ev,scratch⟩

end Discv5.OnDatagram.RISCV64
