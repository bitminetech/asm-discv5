import Proofs.Discv5ShellCloseX86_64MacOSImport

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable slot)
open Discv5.ShellClose.MacOS (Completion Binding)
open Discv5.Bucket.X86_64 (spillAddress spill_one_less read_write_word)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

def atClose (loader : Loader) (regs : Registers) (s : Cpu) : Cpu :=
  match loader.binding with
  | .resolved => importEntry loader s
  | .unresolved => binderReturn s.rip loader regs (atBinder s.rip loader (importEntry loader s))

def lateMemory (loader : Loader) (s : Cpu) : Mem :=
  (helperMemory s).writeSize .q (lazySlot s.rip) loader.closeAPI

def closeMemory (loader : Loader) (s : Cpu) : Mem :=
  match loader.binding with
  | .resolved => callMemory s
  | .unresolved => lateMemory loader s

def importTrace (loader : Loader) (s : Cpu) : List Observation :=
  [observe (ownedCall s) Site.stub.opcode] ++
    match loader.binding with
    | .resolved => []
    | .unresolved =>
      helperTrace s.rip (importEntry loader s) ++ [bindEvent s.rip (atBinder s.rip loader (importEntry loader s))]

private theorem binderFacts (base : Val) (loader : Loader) (regs : Registers) (u : Cpu) :
    (binderReturn base loader regs u).ms = u.ms ∧
      (binderReturn base loader regs u).mem = u.mem.writeSize .q (lazySlot base) loader.closeAPI ∧
      (binderReturn base loader regs u).regs.rsp = u.regs.rsp + 16 ∧
      (binderReturn base loader regs u).regs.rdi = u.regs.rdi ∧
      (binderReturn base loader regs u).rip = loader.closeAPI := by
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  change u.regs.rsp + 8 + 8 = _
  rw [BitVec.add_assoc]
  rfl

private theorem setRip_registers (u : Cpu) (pc : Val) : (u.setRip pc).regs = u.regs := rfl

theorem helper_live (base : Val) (loader : Loader) (u : Cpu) :
    (atBinder base loader u).ms = u.ms := rfl

private theorem unwindTwo (s : Cpu) : spillAddress s 10 + 16 = spillAddress s 8 := by
  rw [← show spillAddress s 9 - 8#64 = spillAddress s 10 from spill_one_less _ _,
      ← show spillAddress s 8 - 8#64 = spillAddress s 9 from spill_one_less _ _]
  change spillAddress s 8 - 8#64 - 8#64 + 16#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  simp

theorem closeFacts {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) :
    (atClose loader regs s).ms = none ∧
      (atClose loader regs s).mem = closeMemory loader s ∧
      (atClose loader regs s).regs.rsp = spillAddress s 8 ∧
      (atClose loader regs s).regs.rdi = Value.trunc .d (slot owned) ∧
      (atClose loader regs s).rip = loader.closeAPI := by
  have call := ownedCallFacts entry
  cases mode : loader.binding with
  | resolved =>
    simp only [atClose, closeMemory, mode]
    let u := ownedCall s
    let p := importTarget loader s.rip
    have regsSame := setRip_registers u p
    have rsp := (congrArg Regs.rsp regsSame).trans call.2.2.1
    have rdi := (congrArg Regs.rdi regsSame).trans call.2.2.2.1
    refine ⟨(setRip_live u p).trans call.1, (setRip_mem u p).trans call.2.1, rsp, rdi, ?_⟩
    change importTarget loader s.rip = loader.closeAPI
    simp [importTarget, mode, Binding.address]
  | unresolved =>
    let u := atBinder s.rip loader (importEntry loader s)
    have helper := helperFacts entry
    have bind := binderFacts s.rip loader regs u
    simp only [atClose, closeMemory, mode]
    have liveBinder := (helper_live s.rip loader (importEntry loader s)).trans
      ((setRip_live (ownedCall s) (importTarget loader s.rip)).trans call.1)
    refine ⟨bind.1.trans liveBinder, ?_, ?_, bind.2.2.2.1.trans helper.2.2.2, bind.2.2.2.2⟩
    · exact bind.2.1.trans (congrArg (fun m => m.writeSize .q (lazySlot s.rip) loader.closeAPI) helper.2.1)
    · exact bind.2.2.1.trans ((congrArg (· + 16) helper.2.2.1).trans (unwindTwo s))

theorem executeImport {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : Cpu} (entry : Entry g loader owned table s) :
    Prefix s.rip (continuation s) loader regs c (ownedCall s)
      (importTrace loader s) (atClose loader regs s) := by
  have call := ownedCallFacts entry
  have stable : Stable s (ownedCall s).mem := call.2.1.symm ▸ stable_all entry (callWrites entry)
  have target : (ownedCall s).mem.readSize .q (lazySlot s.rip) = importTarget loader s.rip :=
    call.2.1.symm ▸ lazyInCall entry
  have stub := executeStub (regs := regs) (c := c) entry call.1 stable call.2.2.2.2 target
  cases mode : loader.binding with
  | resolved => simpa only [importTrace, atClose, mode, List.append_nil] using stub
  | unresolved =>
    let u := importEntry loader s
    have pc : u.rip = helperPC s.rip := by
      change importTarget loader s.rip = helperPC s.rip
      simp [importTarget, mode, Binding.address]
    have facts := helperFacts entry
    have ind : Stable s (putIndex u).mem := facts.1.symm ▸ stable_all entry (indexWrites entry)
    have help : Stable s (atBinder s.rip loader u).mem := facts.2.1.symm ▸ stable_all entry (helperWrites entry)
    have pointer : (atBinder s.rip loader u).mem.readSize .q (binderSlot s.rip) = loader.binderAPI :=
      facts.2.1.symm ▸ (layout_read_word entry (helperWrites entry) 8 (Or.inr rfl)).trans entry.binderTarget
    have liveU : u.ms = none := (setRip_live (ownedCall s) (importTarget loader s.rip)).trans call.1
    have stableU : Stable s u.mem := (setRip_mem (ownedCall s) (importTarget loader s.rip)).symm ▸ stable
    have walk := executeHelper (regs := regs) (c := c) (u := u) entry liveU pc stableU ind help pointer
    have liveB := (helper_live s.rip loader u).trans liveU
    have bind := executeBind (regs := regs) (c := c) (u := atBinder s.rip loader u) entry liveB rfl (bindArgs entry)
    simpa only [importTrace, atClose, mode] using stub.append (walk.append bind)

theorem closeMemoryWrites {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    Writes (allowedWrite s) s.mem (closeMemory loader s) := by
  cases mode : loader.binding with
  | resolved => simpa only [closeMemory, mode] using callWrites entry
  | unresolved =>
    simp only [closeMemory, mode, lateMemory]
    exact (helperWrites entry).trans (bindWrites entry _)

end Discv5.ShellClose.X86_64.MacOS
