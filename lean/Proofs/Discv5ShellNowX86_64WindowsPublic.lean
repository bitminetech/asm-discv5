import Proofs.Discv5ShellNowX86_64WindowsRun

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline
set_option maxRecDepth 4000

def publicTrace (api : Val) (c : Completion) (s : Cpu) : List Observation :=
  [⟨s.rip, 4, none, none, false, []⟩,
   ⟨s.rip + 4, 5, none, some (s.regs.rsp - 48, 8), false, []⟩,
   ⟨s.rip + 0xf00, 6, some (s.rip + 0x23b8, 8), none, false, []⟩,
   ⟨api, 0, none, none, true, c.homeWrites.map (fun (i, _) => s.regs.rsp - 40 + BitVec.ofNat 64 i.val)⟩,
   ⟨s.rip + 9, 4, none, none, false, []⟩,
   ⟨s.rip + 13, 1, some (s.regs.rsp, 8), none, false, []⟩]

theorem trace_shape (api : Val) (c : Completion) (s : Cpu) :
    runTrace api c s = publicTrace api c s := by
  simp [runTrace, publicTrace, observe, importInstruction, reserved_pc, reserved_sp,
    called_pc, called_sp, returned_pc, released_pc, released_sp, importCode, BitVec.add_assoc]
  constructor <;> simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  intros
  rw [← BitVec.add_assoc]
  rfl


theorem trace_public {api otherAPI : Val} {s t : Cpu} {c d : Completion}
    (same : PublicEq api otherAPI s t c d) :
    runTrace api c s = runTrace otherAPI d t := by
  rw [trace_shape, trace_shape]
  cases same with
  | mk base stack link apiEq value offsets =>
    unfold publicTrace
    rw [base, stack, apiEq]
    have maps : c.homeWrites.map (fun (i, _) => t.regs.rsp - 40 + BitVec.ofNat 64 i.val) =
        d.homeWrites.map (fun (i, _) => t.regs.rsp - 40 + BitVec.ofNat 64 i.val) := by
      have mapped := congrArg (List.map (fun (i : Fin 32) => t.regs.rsp - 40 + BitVec.ofNat 64 i.val)) offsets
      simpa [List.map_map, Function.comp_def] using mapped
    rw [maps]

end Discv5.ShellNow.X86_64.Windows
