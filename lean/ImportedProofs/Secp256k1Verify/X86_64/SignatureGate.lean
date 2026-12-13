import ImportedProofs.Secp256k1Verify.X86_64.SignatureCompare
import ImportedProofs.Secp256k1Verify.X86_64.ScalarGrants

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86

def halfOrderAddress : Instr := ⟨.lea .q .rdx {ripRel := true, disp := 0x189a}, 7⟩

theorem half_order_site : checkPath 0xd7 [halfOrderAddress] = true := by decide +kernel

theorem half_order_effect (s : Cpu) (live : s.ms = none) :
    step halfOrderAddress s =
      {s with regs := s.regs.set .rdx (s.rip + 0x18a1#64), rip := s.rip + 7#64} := by
  rw [halfOrderAddress, step_lea .q .rdx _ live rfl]
  simp [Ea.offset, Value.writeView_q, BitVec.add_assoc]

end Discv5.Imported.Secp256k1Verify.X86_64
