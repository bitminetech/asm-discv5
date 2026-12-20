import ImportedProofs.Secp256k1Sign.RecordGuardX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxRecDepth 40000
set_option maxHeartbeats 2300000

theorem payload_events (s : Cpu) (live : s.ms = none) :
    parentTrace payloadGuard s =
      [(s.rip,move .rbp .rax,[]),
       (s.rip + 3,⟨.bin .sub .q (.reg .rbp) (.reg .rsp),3⟩,[]),
       (s.rip + 3 + 3,⟨.mov .d (.reg .rax) (.imm 4),5⟩,[]),
       (s.rip + 3 + 3 + 5,⟨.bin .cmp .q (.reg .rbp) (.imm 233),7⟩,[]),
       (s.rip + 3 + 3 + 5 + 7,⟨.jcc .a 208,6⟩,[])] := by
  simp only [payloadGuard,parentTrace]
  rw [move_effect _ .rbp .rax live,step_sub_reg_reg .q .rbp .rsp (by exact live),
    step_mov_reg_imm .d .rax 4 (by exact live),step_cmp_reg_imm .q .rbp 233 (by exact live)]
  rfl

theorem record_events (s : Cpu) (live : s.ms = none) :
    parentTrace recordGuard s =
      [(s.rip,⟨.bin .sub .q (.reg .rax) (.reg .r12),3⟩,[]),
       (s.rip + 3,move .rdx .rax,[]),
       (s.rip + 3 + 3,⟨.mov .d (.reg .rax) (.imm 4),5⟩,[]),
       (s.rip + 3 + 3 + 5,⟨.bin .cmp .q (.reg .rdx) (.imm 300),7⟩,[]),
       (s.rip + 3 + 3 + 5 + 7,⟨.jcc .a 24,2⟩,[])] := by
  simp only [recordGuard,parentTrace]
  rw [step_sub_reg_reg .q .rax .r12 live,move_effect _ .rdx .rax (by exact live),
    step_mov_reg_imm .d .rax 4 (by exact live),step_cmp_reg_imm .q .rdx 300 (by exact live)]
  rfl

end Discv5.RecordBuild.X86_64
