import ImportedProofs.Secp256k1Sign.DatagramFields
import ImportedProofs.Secp256k1Sign.DatagramClearX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

def normalized (s : Cpu) :=
  let t := execute familyTest s
  if familyWord s = 4#64 then execute clear t else t

private theorem clear_mem (m : Mem) (p : Val) :
    byteView ((m.writeSize .d (p+52) 0).writeSize .q (p+56) 0) = zeroTail (byteView m) p := by
  rw [byteView_write64]
  simp [zeroTail,Mem.writeSize,Size.bytes,Mem.writeN,Crypto.X86_64.byteView_write,
    Arm64.Memory.write32,BitVec.add_assoc]

attribute [local irreducible] execute

theorem normalize_effect (s : Cpu) (base : Val) (pc : s.rip = base+38)
    (live : s.ms = none) (target : canonical (base+61) = true) :
    let t := normalized s
    t.rip = base+61 ∧ byteView t.mem = normalize (byteView s.mem) s.regs.r15 ∧
      t.ms = none ∧ t.regs = s.regs ∧ t.flags.df = s.flags.df := by
  obtain ⟨ip,m,status,regs,df⟩ := family_effect s base pc live target
  dsimp only [normalized,normalize]
  rw [← byteView_read64]
  change _ = _ ∧ _ = (if familyWord s = 4#64 then _ else _) ∧ _
  split
  · rename_i four
    rw [if_pos four] at ip
    rw [clear_effect _ status]
    refine ⟨?_,?_,status,regs,df⟩
    · dsimp only
      rw [ip,BitVec.add_assoc]
      rfl
    · dsimp only
      rw [regs,m,clear_mem]
  · rename_i other
    rw [if_neg other] at ip
    exact ⟨ip,congrArg byteView m,status,regs,df⟩

end Discv5.OnDatagram.X86_64
