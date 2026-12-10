import Proofs.Discv5ShellCloseX86_64MacOSNative

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less spills read_word_unchanged read_write_word)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def contextSlot (s : Cpu) : Region := ⟨s.regs.rdi, 8⟩
def slotRegion (s : Cpu) : Region := ⟨lazySlot s.rip, 8⟩
def binderRegion (s : Cpu) : Region := ⟨binderSlot s.rip, 8⟩

theorem ctxByte {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) {k : Nat} (fit : k < 8) :
    (contextSlot s).Contains (s.regs.rdi + BitVec.ofNat 64 k) := by
  have valid := entry.stable (context s) (by simp [allowedRead])
  change s.regs.rdi.toNat + 64 ≤ 2 ^ 64 at valid
  exact region_offset _ (by change s.regs.rdi.toNat + 8 ≤ 2 ^ 64; omega) _ fit

theorem ctxIn {s : Cpu} {p : Val} (h : (contextSlot s).Contains p) : (context s).Contains p := by
  obtain ⟨low, high⟩ := h
  change p.toNat < s.regs.rdi.toNat + 8 at high
  exact ⟨low, show p.toNat < s.regs.rdi.toNat + 64 by omega⟩

theorem markWrites {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (m : Mem) :
    Writes (allowedWrite s) m (m.writeSize .q s.regs.rdi closed) :=
  wordWrites m _ _ (fun _ fit => ⟨contextSlot s, by simp [contextSlot, allowedWrite], ctxByte entry fit⟩)

theorem bindWrites {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (m : Mem) :
    Writes (allowedWrite s) m (m.writeSize .q (lazySlot s.rip) loader.closeAPI) := by
  have valid := entry.stable (slotRegion s) (by simp [slotRegion, allowedRead, loaderData])
  exact wordWrites m _ _ (fun _ fit => ⟨slotRegion s, by simp [slotRegion, allowedWrite], region_offset _ valid _ fit⟩)

theorem stack_spill {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (m : Mem) (value : Val) {n k : Nat}
    (p : 0 < n) (q : 0 < k) (np : n ≤ 10) (nq : k ≤ 10) (hne : n ≠ k) :
    (m.writeSize .q (spillAddress s k) value).readSize .q (spillAddress s n) =
      m.readSize .q (spillAddress s n) :=
  wordApart (fun _ i _ j => stackWordApart entry p q np nq hne i j)

theorem savedSpill {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (n : Nat) (fit : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases last : i = n
    · subst i
      exact read_write_word _ _ _
    · rw [stack_spill entry _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

theorem contextAfterSpills {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    (spills s 6).readSize .q s.regs.rdi = s.mem.readSize .q s.regs.rdi := by
  have distinct := (frameAwayRead entry).1
  apply read_word_unchanged
  intro i fit
  exact spillOut entry 6 (by decide) _ (fun h => distinct _ (ctxIn (ctxByte entry fit)) h)

theorem lazyAfterSpills {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    (spills s 6).readSize .q (lazySlot s.rip) = s.mem.readSize .q (lazySlot s.rip) := by
  apply stackReadKeeps (spillOut entry 6 (by decide)) (slotRegion s)
  · exact entry.stable _ (by simp [slotRegion, allowedRead, loaderData])
  · exact fun a atSlot atFrame => (frameAwayRead entry).2.2.1 a atFrame atSlot
  · rfl

theorem bindPreservesStack {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (m : Mem) {n : Nat} (pos : 0 < n) (fit : n ≤ 10) :
    (m.writeSize .q (lazySlot s.rip) loader.closeAPI).readSize .q (spillAddress s n) =
      m.readSize .q (spillAddress s n) := by
  have valid := entry.stable (slotRegion s) (by simp [slotRegion, allowedRead, loaderData])
  apply wordApart
  intro i hi j hj eq
  have inside := slotInside entry pos fit hi
  rw [eq] at inside
  exact (frameAwayRead entry).2.2.1 _ inside (region_offset _ valid _ hj)

theorem markPreservesStack {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (m : Mem) {n : Nat} (pos : 0 < n) (fit : n ≤ 10) :
    (m.writeSize .q s.regs.rdi closed).readSize .q (spillAddress s n) =
      m.readSize .q (spillAddress s n) := by
  apply wordApart
  intro i hi j hj eq
  have inside := slotInside entry pos fit hi
  rw [eq] at inside
  exact (frameAwayRead entry).1 _ (ctxIn (ctxByte entry hj)) inside

end Discv5.ShellClose.X86_64.MacOS
