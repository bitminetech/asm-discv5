import Proofs.Discv5ShellCloseX86_64MacOSDispatch

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.Bucket.X86_64 (spillAddress spill_one_less read_write_word writeN_outside read_written_byte)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

def resolvedState (base api : Val) (u : Cpu) : Cpu :=
  {u with mem := u.mem.writeSize .q (lazySlot base) api}

theorem sample_resolved {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    let u := resolvedState s.rip loader.closeAPI (ownedCall s)
    step Site.stub.opcode u = u.setRip loader.closeAPI := by
  let u := resolvedState s.rip loader.closeAPI (ownedCall s)
  have facts := ownedCallFacts entry
  have target := (entry.executableReturns loader.closeAPI (by simp)).1
  have effect : u.mem.readSize .q (u.rip + 6 + 0x42a4) = loader.closeAPI := by
    have pc : u.rip = stubPC s.rip := facts.2.2.2.2
    rw [pc]
    exact read_write_word ..
  exact ripJump_effect u 0x42a4 loader.closeAPI facts.1 effect target

private theorem writeWordVisibleIdempotent (m : Mem) (base v a : Val) :
    ((m.writeSize .q base v).writeSize .q base v).read a = (m.writeSize .q base v).read a := by
  by_cases point : ∃ i < 8, a = base + BitVec.ofNat 64 i
  · obtain ⟨i,fit,rfl⟩ := point
    change ((m.writeN base v 8).writeN base v 8).read (base + BitVec.ofNat 64 i) = _
    rw [read_written_byte _ _ _ _ _ fit (by decide)]
    exact (read_written_byte _ _ _ _ _ fit (by decide)).symm
  · exact writeN_outside _ _ _ _ 8 (fun i fit h => point ⟨i,fit,h⟩)

theorem binder_visible_idempotent (base : Val) (loader : Loader) (regs : Registers) (u : Cpu) (a : Val) :
    (binderReturn base loader regs (resolvedState base loader.closeAPI u)).mem.read a =
      (binderReturn base loader regs u).mem.read a :=
  writeWordVisibleIdempotent u.mem (lazySlot base) loader.closeAPI a

private theorem argumentsAfterResolution {g : Grants} {loader : Loader} {owned : Option Socket}
    {table : DescriptorTable} {s u : Cpu} (entry : Entry g loader owned table s)
    (exactStack : u.regs.rsp = spillAddress s 10) (original : BindArguments s.rip u) :
    BindArguments s.rip (resolvedState s.rip loader.closeAPI u) := by
  have nextWord : u.regs.rsp + 8#64 = spillAddress s 9 := by
    rw [exactStack, ← show spillAddress s 9 - 8#64 = spillAddress s 10 from spill_one_less _ _, BitVec.sub_add_cancel]
  have firstRead : (resolvedState s.rip loader.closeAPI u).mem.readSize .q u.regs.rsp =
      u.mem.readSize .q u.regs.rsp := by
    rw [exactStack]
    exact bindPreservesStack entry _ (by decide) (by decide)
  have secondRead : (resolvedState s.rip loader.closeAPI u).mem.readSize .q (u.regs.rsp + 8#64) =
      u.mem.readSize .q (u.regs.rsp + 8#64) := by
    rw [nextWord]
    exact bindPreservesStack entry _ (by decide) (by decide)
  exact ⟨firstRead.trans original.1, secondRead.trans original.2⟩

theorem bind_arguments_survive_resolution {g : Grants} {loader : Loader} {owned : Option Socket}
    {table : DescriptorTable} {s : Cpu} (entry : Entry g loader owned table s) :
    BindArguments s.rip
      (resolvedState s.rip loader.closeAPI (atBinder s.rip loader (importEntry loader s))) :=
  argumentsAfterResolution entry (helperFacts entry).2.2.1 (bindArgs entry)

private theorem bindRace {g : Grants} {loader : Loader} {owned : Option Socket}
    {table : DescriptorTable} {s u : Cpu} (entry : Entry g loader owned table s)
    (live : u.ms = none) (pc : u.rip = loader.binderAPI)
    (sp : u.regs.rsp = spillAddress s 10) (args : BindArguments s.rip u)
    (regs : Registers) (c : Completion) :
    let patched := resolvedState s.rip loader.closeAPI u
    Prefix s.rip (continuation s) loader regs c patched [bindEvent s.rip u] (binderReturn s.rip loader regs patched) ∧
      (∀ a, (binderReturn s.rip loader regs patched).mem.read a =
        (binderReturn s.rip loader regs u).mem.read a) :=
  ⟨executeBind (u := resolvedState s.rip loader.closeAPI u) entry live pc
      (argumentsAfterResolution entry sp args),
    binder_visible_idempotent s.rip loader regs u⟩

theorem lazyRace {g : Grants} {loader : Loader} {owned : Option Socket}
    {table : DescriptorTable} {s : Cpu} (entry : Entry g loader owned table s)
    (regs : Registers) (c : Completion) :
    let u := atBinder s.rip loader (importEntry loader s)
    let patched := resolvedState s.rip loader.closeAPI u
    Prefix s.rip (continuation s) loader regs c patched [bindEvent s.rip u] (binderReturn s.rip loader regs patched) ∧
      (∀ a, (binderReturn s.rip loader regs patched).mem.read a =
        (binderReturn s.rip loader regs u).mem.read a) :=
  bindRace (u := atBinder s.rip loader (importEntry loader s)) entry
    ((helper_live s.rip loader (importEntry loader s)).trans
      ((setRip_live (ownedCall s) (importTarget loader s.rip)).trans (ownedCallFacts entry).1))
    rfl (helperFacts entry).2.2.1 (bindArgs entry) regs c

end Discv5.ShellClose.X86_64.MacOS
