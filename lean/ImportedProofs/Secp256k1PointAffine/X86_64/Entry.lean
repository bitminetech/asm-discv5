import ImportedProofs.Secp256k1PointAffine.X86_64.Code
import Proofs.Ed25519ScalarReduce.X86FinalArgs
import Proofs.KzgFrMul.X86Access

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def capture : List Instr := [move .rbx .rdi, move .rbp .rsi, ripLea .r15 0x60d]
def arguments : List Instr :=
  [move .rdi .rsp, leaq .rsi .rbp 64, ripLea .rdx 0x72b, move .rcx .r15]

private abbrev oneStores := Crypto.Ed25519.ScalarReduce.X86_64.writeOne
private abbrev oneMemory := Crypto.Ed25519.ScalarReduce.X86_64.oneMemory

def entryState (s : Cpu) : Cpu := execute entry s

theorem entry_split : entry = ((callerEnter 72 4 ++ capture) ++ oneStores) ++ arguments := rfl

structure EntryCapture (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 13#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  xy : t.regs.get .rbx = s.regs.get .rdi
  point : t.regs.get .rbp = s.regs.get .rsi
  table : t.regs.get .r15 = s.rip + 0x61a#64
  memory : t.mem = s.mem
  live : t.ms = none

set_option linter.unusedSimpArgs false in

theorem capture_effect (s : Cpu) (live : s.ms = none) :
    EntryCapture s (execute capture s) := by
  simp only [capture, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [ripLea, step_lea .q .r15 _ (by rfl) rfl]
  constructor <;>
    simp (config := {decide := true}) [live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setRip, Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]

structure EntryPointers (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 17#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  xy : t.regs.get .rbx = s.regs.get .rbx
  point : t.regs.get .rbp = s.regs.get .rbp
  table : t.regs.get .r15 = s.regs.get .r15
  destination : t.regs.get .rdi = s.regs.get .rsp
  z : t.regs.get .rsi = s.regs.get .rbp + 64#64
  exponent : t.regs.get .rdx = s.rip + 0x739#64
  modulus : t.regs.get .rcx = s.regs.get .r15
  memory : t.mem = s.mem
  live : t.ms = none

set_option linter.unusedSimpArgs false in

theorem pointers_effect (s : Cpu) (live : s.ms = none) :
    EntryPointers s (execute arguments s) := by
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [leaq, step_lea .q .rsi _ (by rfl) rfl, ripLea, step_lea .q .rdx _ (by rfl) rfl]
  simp only [move_effect, live]
  constructor <;>
    simp (config := {decide := true}) [live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setRip, Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]

structure Entered (s t : Cpu) : Prop where
  atCall : t.rip = s.rip + 0x50#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 120#64
  xy : t.regs.get .rbx = s.regs.get .rdi
  point : t.regs.get .rbp = s.regs.get .rsi
  table : t.regs.get .r15 = s.rip + 0x628#64
  destination : t.regs.get .rdi = s.regs.get .rsp - 120#64
  z : t.regs.get .rsi = s.regs.get .rsi + 64#64
  exponent : t.regs.get .rdx = s.rip + 0x778#64
  modulus : t.regs.get .rcx = s.rip + 0x628#64
  memory : t.mem = oneMemory {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 120#64), mem := pushedMemory s 6}
  live : t.ms = none

theorem entry_effect (s : Cpu) (live : s.ms = none) : Entered s (entryState s) := by
  unfold entryState
  rw [entry_split, execute_append, execute_append, execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 72 4
  let captured := execute capture framed
  have entered := entered_caller_state s 72 4
  have front := capture_effect framed (entered.1.trans live)
  have one := Crypto.Ed25519.ScalarReduce.X86_64.write_one_effect captured front.live
  rw [one]
  let written : Cpu := {captured with mem := oneMemory captured, rip := captured.rip + 36#64}
  have pointers := pointers_effect written front.live
  have stack : framed.regs.get .rsp = s.regs.get .rsp - 120#64 := by
    change (enteredCaller s 72 4).regs.get .rsp = _
    rw [entered.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have xy : framed.regs.get .rdi = s.regs.get .rdi := by
    change (enteredCaller s 72 4).regs.get .rdi = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have point : framed.regs.get .rsi = s.regs.get .rsi := by
    change (enteredCaller s 72 4).regs.get .rsi = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have pc : framed.rip = s.rip + 14#64 := entered.2.1
  have table : captured.regs.get .r15 = s.rip + 0x628#64 := by rw [front.table, pc, BitVec.add_assoc]; rfl
  have stackCaptured := front.stack.trans stack
  refine ⟨?_, pointers.stack.trans stackCaptured, pointers.xy.trans (front.xy.trans xy),
    pointers.point.trans (front.point.trans point), pointers.table.trans table,
    pointers.destination.trans stackCaptured, pointers.z.trans (congrArg (· + 64#64) (front.point.trans point)),
    ?_, pointers.modulus.trans table, ?_, pointers.live⟩
  · rw [pointers.pc]
    change captured.rip + 36#64 + 17#64 = _
    rw [front.pc, pc]
    bv_omega
  · rw [pointers.exponent]
    change captured.rip + 36#64 + 0x739#64 = _
    rw [front.pc, pc]
    bv_omega
  · rw [pointers.memory]
    change oneMemory captured = _
    unfold oneMemory Crypto.Ed25519.ScalarReduce.X86_64.oneMemory
    rw [stackCaptured, front.memory, entered.2.2.2, Regs.get_set_same]

open Crypto.Baseline (Authority)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted pushInstruction push_grants)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append)

private theorem push_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map pushInstruction) s) :
    DataGrants a (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

private theorem one_data {a : Authority} {s : Cpu}
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a oneStores s) :
    DataGrants a oneStores s :=
  ⟨grants.1, grants.2.1, grants.2.2.1, grants.2.2.2.1, trivial⟩

theorem reserve_shape : callerEnter 72 4 = saveSlots.map pushInstruction ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩] := by decide +kernel

theorem entry_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (saved : ∀ off, off + 8 ≤ 48 → DataPermitted a
      ⟨true, s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off, 8⟩)
    (one : ∀ off, off + 8 ≤ 32 → DataPermitted a
      ⟨true, s.regs.get .rsp - 88#64 + BitVec.ofNat 64 off, 8⟩) :
    DataGrants a entry s := by
  rw [entry_split, data_grants_append, data_grants_append, data_grants_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [reserve_shape, data_grants_append]
    refine ⟨push_data _ _ (push_grants saveSlots (s.regs.get .rsp - 48#64) s live ?_ saved),
      ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
    exact (BitVec.sub_add_cancel _ _).symm
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · rw [execute_append, caller_enter_execution _ _ _ live]
    let framed := enteredCaller s 72 4
    let captured := execute capture framed
    have entered := entered_caller_state s 72 4
    have front := capture_effect framed (entered.1.trans live)
    have stack : captured.regs.get .rsp = s.regs.get .rsp - 120#64 := by
      rw [front.stack]
      change (enteredCaller s 72 4).regs.get .rsp = _
      rw [entered.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
      rfl
    have store (off : Nat) (fits : off + 8 ≤ 32) :
        DataPermitted a ⟨true, captured.regs.get .rsp + BitVec.ofNat 64 (32 + off), 8⟩ := by
      rw [stack, BitVec.ofNat_add, ← BitVec.add_assoc]
      have addr : s.regs.get .rsp - 120#64 + BitVec.ofNat 64 32 = s.regs.get .rsp - 88#64 := by
        change s.regs.get .rsp - 120#64 + 32#64 = _
        bv_omega
      rw [addr]
      exact one off fits
    have full := Crypto.Ed25519.ScalarReduce.X86_64.final_arguments_granted a captured front.live
      (store 0 (by decide)) (store 8 (by decide)) (store 16 (by decide)) (store 24 (by decide))
    have stores : Crypto.Kzg.FrMul.X86_64.DataGrants a oneStores captured :=
      ((Crypto.Kzg.FrMul.X86_64.data_grants_append a oneStores Crypto.Ed25519.ScalarReduce.X86_64.finalPointers captured).mp full).1
    exact one_data stores
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

end Discv5.Imported.Secp256k1PointAffine.X86_64
