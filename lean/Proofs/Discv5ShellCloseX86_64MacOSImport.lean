import Proofs.Discv5ShellCloseX86_64MacOSPaths

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot)
open Discv5.ShellClose.MacOS (Completion Binding)
open Discv5.Bucket.X86_64 (spillAddress spill_one_less read_write_word spills)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

def importEntry (loader : Loader) (s : Cpu) : Cpu :=
  (ownedCall s).setRip (importTarget loader s.rip)

def indexMemory (s : Cpu) : Mem := (callMemory s).writeSize .q (spillAddress s 9) bindIndex

def helperMemory (s : Cpu) : Mem :=
  (indexMemory s).writeSize .q (spillAddress s 10) (loaderCookie s.rip)

private theorem indexPush (u : Cpu) : (putIndex u).mem = u.mem.writeSize .q (u.regs.rsp - 8#64) bindIndex ∧
    (putIndex u).regs.rsp = u.regs.rsp - 8#64 ∧ (putIndex u).regs.rdi = u.regs.rdi := ⟨rfl,rfl,rfl⟩

private theorem cookiePush (base : Val) (u : Cpu) :
    (atBinder base loader u).mem = (putIndex u).mem.writeSize .q ((putIndex u).regs.rsp - 8#64) (loaderCookie base) ∧
    (atBinder base loader u).regs.rsp = (putIndex u).regs.rsp - 8#64 ∧
    (atBinder base loader u).regs.rdi = (putIndex u).regs.rdi := ⟨rfl,rfl,rfl⟩

theorem helperFacts {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    (putIndex (importEntry loader s)).mem = indexMemory s ∧
    (atBinder s.rip loader (importEntry loader s)).mem = helperMemory s ∧
    (atBinder s.rip loader (importEntry loader s)).regs.rsp = spillAddress s 10 ∧
    (atBinder s.rip loader (importEntry loader s)).regs.rdi = Value.trunc .d (slot owned) := by
  let u := importEntry loader s
  have cf := ownedCallFacts entry
  have um : u.mem = callMemory s := (setRip_mem _ _).trans cf.2.1
  have us : u.regs.rsp = spillAddress s 8 := cf.2.2.1
  have ud : u.regs.rdi = Value.trunc .d (slot owned) := cf.2.2.2.1
  have index := indexPush u
  have im : (putIndex u).mem = indexMemory s := by
    rw [index.1, um, us, spill_one_less]
    rfl
  have ix : (putIndex u).regs.rsp = spillAddress s 9 := by rw [index.2.1, us, spill_one_less]
  have cookie := cookiePush (loader := loader) s.rip u
  refine ⟨im, ?_, ?_, cookie.2.2.trans (index.2.2.trans ud)⟩
  · rw [cookie.1, im, ix, spill_one_less]
    rfl
  · rw [cookie.2.1, ix, spill_one_less]

theorem callWrites {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) : Writes (allowedWrite s) s.mem (callMemory s) :=
  ((spillsWrites entry 6 (by decide)).trans (markWrites entry _)).trans
    (stackWrites entry _ 8 _ (by decide) (by decide))

theorem indexWrites {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) : Writes (allowedWrite s) s.mem (indexMemory s) :=
  (callWrites entry).trans (stackWrites entry _ 9 _ (by decide) (by decide))

theorem helperWrites {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) : Writes (allowedWrite s) s.mem (helperMemory s) :=
  (indexWrites entry).trans (stackWrites entry _ 10 _ (by decide) (by decide))

theorem lazyInCall {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    (callMemory s).readSize .q (lazySlot s.rip) = importTarget loader s.rip := by
  have valid := entry.stable (slotRegion s) (by simp [slotRegion, allowedRead, loaderData])
  have apart := layout_disjoint entry 4 7 (by change _ < 9; decide) (by change _ < 9; decide) (by decide)
  have stack := (frameAwayRead entry).2.2.1
  have unchanged : (callMemory s).readSize .q (lazySlot s.rip) = (spills s 6).readSize .q (lazySlot s.rip) := by
    unfold callMemory markedMemory
    rw [wordApart, wordApart]
    · intro i hi j hj eq
      have a : (slotRegion s).Contains (lazySlot s.rip + BitVec.ofNat 64 i) := region_offset _ valid _ hi
      rw [eq] at a
      exact apart _ (ctxIn (ctxByte entry hj)) a
    · intro i hi j hj eq
      have a : (slotRegion s).Contains (lazySlot s.rip + BitVec.ofNat 64 i) := region_offset _ valid _ hi
      rw [eq] at a
      exact stack _ (slotInside entry (n := 8) (by decide) (by decide) hj) a
  exact unchanged.trans ((lazyAfterSpills entry).trans entry.closeTarget)

theorem bindArgs {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    BindArguments s.rip (atBinder s.rip loader (importEntry loader s)) := by
  have facts := helperFacts entry
  unfold BindArguments
  rw [facts.2.1, facts.2.2.1]
  have plus8 : spillAddress s 10 + 8#64 = spillAddress s 9 := by
    rw [← show spillAddress s 9 - 8#64 = spillAddress s 10 from spill_one_less _ _, BitVec.sub_add_cancel]
  change (helperMemory s).readSize .q (spillAddress s 10) = _ ∧
    (helperMemory s).readSize .q (spillAddress s 10 + 8#64) = _
  rw [plus8]
  refine ⟨read_write_word .., ?_⟩
  unfold helperMemory
  rw [stack_spill entry _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact read_write_word ..

end Discv5.ShellClose.X86_64.MacOS
