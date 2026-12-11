import Proofs.Discv5ShellNowX86_64WindowsRun

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline
set_option maxRecDepth 4000

def publicTrace (api : Val) (c : Completion) (s : Cpu) : List Observation :=
  [⟨s.rip, 4, none, none, false, []⟩,
   ⟨s.rip + 4, 5, none, none, false, []⟩,
   ⟨s.rip + 9, 5, none, some (s.regs.rsp - 48, 8), false, []⟩,
   ⟨s.rip + 0xf20, 6, some (s.rip + 0x2428, 8), none, false, []⟩,
   ⟨api, 0, none, some (s.regs.rsp - 8, 8), true, c.homeWrites.map (fun (i, _) => s.regs.rsp - 40 + BitVec.ofNat 64 i.val)⟩,
   ⟨s.rip + 14, 5, some (s.regs.rsp - 8, 8), none, false, []⟩,
   ⟨s.rip + 19, 2, none, none, false, []⟩,
   ⟨s.rip + 21, 5, none, none, false, []⟩,
   ⟨s.rip + 26, 3, none, none, false, []⟩,
   ⟨s.rip + 29, 4, none, none, false, []⟩,
   ⟨s.rip + 33, 1, some (s.regs.rsp, 8), none, false, []⟩]

theorem trace_shape {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    runTrace api c s = publicTrace api c s := by
  have values := before_divide e c
  have addr : s.regs.rsp - 40#64 + 32#64 = s.regs.rsp - 8#64 := by bv_decide
  have push : s.regs.rsp - 40#64 - 8#64 = s.regs.rsp - 48#64 := by bv_decide
  have home : s.regs.rsp - 48#64 + 8#64 = s.regs.rsp - 40#64 := by bv_decide
  simp [runTrace, publicTrace, observe, observeAPI, importInstruction, reserved_pc, arguments_pc,
    arguments_sp, called_pc, called_sp, called_rcx, returned_pc, returned_sp, loaded_pc, loadInstruction,
    values.2.1, values.2.2.2.2.2.1, (divided_info e c).1, released_pc, released_sp e c, importCode,
    Cpu.setRip, addr, push, home, BitVec.add_assoc]

theorem trace_public {g h : Grants} {api otherAPI : Val} {s t : Cpu} {c d : Completion}
    (left : Entry g api s) (right : Entry h otherAPI t) (same : PublicEq api otherAPI s t c d) :
    runTrace api c s = runTrace otherAPI d t := by
  rw [trace_shape left c, trace_shape right d]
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
