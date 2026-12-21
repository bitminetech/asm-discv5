import ImportedProofs.Secp256k1Sign.InitEventsX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Discv5.RecordBuild.X86_64 (parent_append)

set_option maxRecDepth 42000
set_option maxHeartbeats 5000000

theorem setup_events (s : Cpu) (live : s.ms = none) :
    parentTrace setup s = linear s.rip setup
      [[⟨false,s.regs.get .rbx + 32,8⟩],
       [⟨true,s.regs.get .rbp + 104,8⟩],
       [],
       [⟨false,s.regs.get .rbx + 112,8⟩],
       [⟨true,s.regs.get .rbp + 2056 + 0,8⟩],
       [⟨false,s.regs.get .rbx + 120,8⟩],
       [⟨true,s.regs.get .rbp + 2056 + 8,8⟩]] := by
  rw [setup,parentTrace,step_mov_reg_mem .q .rax (fromReg .rbx 32) live rfl,
    parentTrace,step_mov_mem_reg .q (fromReg .rbp 104) .rax (by exact live) rfl,
    parentTrace,step_lea .q .rdi _ (by exact live) rfl,
    parentTrace,step_mov_reg_mem .q .rax (fromReg .rbx 112) (by exact live) rfl,
    parentTrace,step_mov_mem_reg .q (fromReg .rdi 0) .rax (by exact live) rfl,
    parentTrace,step_mov_reg_mem .q .rax (fromReg .rbx 120) (by exact live) rfl]
  change linear s.rip setup
      [[⟨false,s.regs.get .rbx + 0#64 + 32,8⟩],
       [⟨true,s.regs.get .rbp + 0#64 + 104,8⟩],
       [],
       [⟨false,s.regs.get .rbx + 0#64 + 112,8⟩],
       [⟨true,s.regs.get .rbp + 0#64 + 2056 + 0#64 + 0,8⟩],
       [⟨false,s.regs.get .rbx + 0#64 + 120,8⟩],
       [⟨true,s.regs.get .rbp + 0#64 + 2056 + 0#64 + 8,8⟩]] = _
  simp only [BitVec.add_zero]
  rfl

theorem capOps_events (s : Cpu) (src bound dst : Val) (live : s.ms = none) :
    parentTrace (capOps src bound dst) s = linear s.rip (capOps src bound dst)
      [[⟨false,s.regs.get .rbx + src,8⟩],
       [],
       [],
       [],
       [⟨true,s.regs.get .rdi + dst,8⟩]] := by
  rw [capOps,parentTrace,step_mov_reg_mem .q .rax _ live rfl,
    parentTrace,step_mov_reg_imm .d .rcx _ (by exact live),
    parentTrace,step_cmp_reg_reg .q .rax .rcx (by exact live),
    parentTrace,cmov_effect (by exact live)]
  change linear s.rip (capOps src bound dst)
      [[⟨false,s.regs.get .rbx + 0#64 + src,8⟩],
       [],
       [],
       [],
       [⟨true,s.regs.get .rdi + 0#64 + dst,8⟩]] = _
  simp only [BitVec.add_zero]
  rfl

/-- The parent observer has no memory SETcc case. Include its one-byte store. -/
def trace : List Instr → Cpu → List Event
  | [], _ => []
  | i :: is, s =>
    let data := match i.op with
      | .setcc _ (.mem ea) => [⟨true,ea.addr s (s.rip + BitVec.ofNat 64 i.len),1⟩]
      | _ => (Crypto.P256.PointLoad.X86_64.Image.parent.observes s i).getD []
    (s.rip,i,data) :: trace is (step i s)

theorem trace_append (is js : List Instr) (s : Cpu) :
    trace (is ++ js) s = trace is s ++ trace js (execute is s) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append,trace,ih];rfl

theorem lan_events (s : Cpu) (live : s.ms = none) :
    trace lan s = linear s.rip lan
      [[⟨false,s.regs.get .rbx + 144,8⟩],
       [⟨true,s.regs.get .rdi + 32,1⟩],
       [],
       []] := by
  rw [lan,trace,step_cmp_mem_imm .q _ 0 live rfl,
    trace,step_setcc_mem .ne _ (by exact live) rfl,
    trace,move_effect _ .rdi .rbp (by exact live)]
  change linear s.rip lan
      [[⟨false,s.regs.get .rbx + 0#64 + 144,8⟩],
       [⟨true,s.regs.get .rdi + 0#64 + 32,1⟩],
       [],
       []] = _
  simp only [BitVec.add_zero]
  rfl

theorem timers_events (s : Cpu) (live : s.ms = none) :
    parentTrace timers s = linear s.rip timers
      [[⟨false,s.regs.get .rbx + 72,8⟩],
       [⟨true,s.regs.get .rbp + 152,8⟩],
       [],
       [⟨true,s.regs.get .rbp + 160,8⟩]] := by
  rw [timers,parentTrace,step_mov_reg_mem .q .rax _ live rfl,
    parentTrace,step_mov_mem_reg .q (fromReg .rbp 152) .rax (by exact live) rfl,
    parentTrace,step_add_reg_op .q .rax false (.imm 1000) (by exact live) rfl]
  change linear s.rip timers
      [[⟨false,s.regs.get .rbx + 0#64 + 72,8⟩],
       [⟨true,s.regs.get .rbp + 0#64 + 152,8⟩],
       [],
       [⟨true,s.regs.get .rbp + 0#64 + 160,8⟩]] = _
  simp only [BitVec.add_zero]
  rfl

end Discv5.Init.X86_64
