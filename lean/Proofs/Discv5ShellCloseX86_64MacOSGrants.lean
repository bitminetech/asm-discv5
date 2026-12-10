import Proofs.Discv5ShellCloseX86_64MacOSResult

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.Bucket.X86_64 (spillAddress)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

private def Read (g : Grants) (s : Cpu) (a : Val) (n : Nat) : Prop :=
  ∃ r ∈ allowedRead s, ∀ i < n, let p := a + BitVec.ofNat 64 i
    r.Contains p ∧ canonical p = true ∧ g.read p

private def Write (g : Grants) (s : Cpu) (a : Val) (n : Nat) : Prop :=
  ∃ r ∈ allowedWrite s, ∀ i < n, let p := a + BitVec.ofNat 64 i
    r.Contains p ∧ canonical p = true ∧ g.write p

private theorem codeBytes {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (site : Site) :
    ∃ r ∈ code s.rip, ∀ i < site.width,
      let a := site.address s.rip + BitVec.ofNat 64 i
      r.Contains a ∧ canonical a = true ∧ g.exec a := by
  let r : Region := ⟨site.start s.rip, site.section.length⟩
  have member := site.region s.rip
  refine ⟨r, member, fun i fit => ?_⟩
  have ins : r.Contains (site.address s.rip + BitVec.ofNat 64 i) := by
    unfold Site.address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact region_offset _ (entry.stable r (List.mem_append_left _ member)) _
      (by have := site.fits; change site.offset + i < site.section.length; omega)
  exact ⟨ins, entry.execGrant r member _ ins⟩

private theorem allowSite {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (site : Site) {reads writes}
    (rd : ∀ a n, (a,n) ∈ reads → Read g s a n)
    (wr : ∀ a n, (a,n) ∈ writes → Write g s a n) :
    Granted g s (eventAt s.rip site reads writes) :=
  ⟨fun _ => codeBytes entry site, rd, wr⟩

private theorem readBytes {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) {r : Region} {a : Val} {n : Nat}
    (member : r ∈ allowedRead s) (h : ∀ i < n, r.Contains (a + BitVec.ofNat 64 i)) :
    Read g s a n :=
  ⟨r, member, fun i fit => ⟨h i fit, entry.readGrant _ member _ (h i fit)⟩⟩

private theorem writeBytes {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) {r : Region} {a : Val} {n : Nat}
    (member : r ∈ allowedWrite s) (h : ∀ i < n, r.Contains (a + BitVec.ofNat 64 i)) :
    Write g s a n :=
  ⟨r, member, fun i fit => ⟨h i fit, entry.writeGrant _ member _ (h i fit)⟩⟩

private theorem stackRead {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) {n : Nat} (lo : 0 < n) (hi : n ≤ 10) :
    Read g s (stackAt s.regs.rsp n) 8 :=
  readBytes entry (r := frame s) (by simp [allowedRead]) (fun _ fit => slotInside entry lo hi fit)

private theorem stackWrite {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) {n : Nat} (lo : 0 < n) (hi : n ≤ 10) :
    Write g s (stackAt s.regs.rsp n) 8 :=
  writeBytes entry (r := frame s) (by simp [allowedWrite]) (fun _ fit => slotInside entry lo hi fit)

private theorem readWhole {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (r : Region) (member : r ∈ allowedRead s) :
    Read g s r.base r.size :=
  readBytes entry member (fun _ fit => region_offset _ (entry.stable _ (List.mem_append_right _ member)) _ fit)

private theorem slotWrite {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    Write g s (lazySlot s.rip) 8 :=
  writeBytes entry (r := slotRegion s) (by simp [slotRegion, allowedWrite])
    (fun _ fit => region_offset _ (entry.stable (slotRegion s) (by simp [slotRegion, allowedRead, loaderData])) _ fit)

private theorem binderRead {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    Read g s (stackAt s.regs.rsp 10) 16 := by
  apply readBytes entry (r := frame s) (by simp [allowedRead])
  intro i fit
  by_cases hi : i < 8
  · exact slotInside entry (n := 10) (by decide) (by decide) hi
  · have shift : stackAt s.regs.rsp 10 + BitVec.ofNat 64 i =
        spillAddress s 9 + BitVec.ofNat 64 (i-8) := by
      change spillAddress s 10 + BitVec.ofNat 64 i = _
      rw [show i = 8+(i-8) by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
        ← show spillAddress s 9 - 8#64 = spillAddress s 10 from Discv5.Bucket.X86_64.spill_one_less _ _,
        BitVec.sub_add_cancel]
      simp
    rw [shift]
    exact slotInside entry (n := 9) (by decide) (by decide) (by omega)

private theorem singleton {P : Val → Nat → Prop} {a : Val} {n : Nat} (h : P a n) :
    ∀ b i, (b,i) ∈ [(a,n)] → P b i := by
  intro b i fit
  simp only [List.mem_singleton, Prod.mk.injEq] at fit
  obtain ⟨rfl,rfl⟩ := fit
  exact h

private theorem plain {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (site : Site) :
    Granted g s (eventAt s.rip site) :=
  allowSite entry site (by simp) (by simp)

private theorem reading {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (site : Site) {a : Val} {n : Nat}
    (h : Read g s a n) : Granted g s (eventAt s.rip site [(a,n)]) :=
  allowSite entry site (singleton h) (by simp)

private theorem writing {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (site : Site) {a : Val} {n : Nat}
    (h : Write g s a n) : Granted g s (eventAt s.rip site [] [(a,n)]) :=
  allowSite entry site (by simp) (singleton h)

theorem publicHead_granted {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) {e : Observation}
    (mem : e ∈ publicHead s.rip s.regs.rsp s.regs.rdi) : Granted g s e := by
  rw [publicHead, List.mem_append] at mem
  rcases mem with before | after
  · obtain ⟨i, member,rfl⟩ := List.mem_map.mp before
    have fit := List.mem_range.mp member
    have form : (⟨s.rip + BitVec.ofNat 64 mainOffsets[i]!, if i < 2 then 1 else 2,
        [], [(stackAt s.regs.rsp (i+1),8)], none⟩ : Observation) =
          eventAt s.rip (wrap i (by omega)) [] [(stackAt s.regs.rsp (i+1),8)] := by
      have possible : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [form]
    exact writing entry _ (stackWrite entry (by omega) (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
    rcases after with rfl | rfl | rfl | rfl | rfl
    · exact plain entry _
    · exact plain entry _
    · exact reading entry _ (readBytes entry (r := context s) (by simp [allowedRead])
        (fun _ fit => ctxIn (ctxByte entry fit)))
    · exact plain entry _
    · exact plain entry _

theorem publicPath_granted {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) {e : Observation}
    (mem : e ∈ publicPath loader s.rip s.regs.rsp s.regs.rdi (found s)) : Granted g s e := by
  by_cases h : found s = closed
  · simp [publicPath, h] at mem
  · simp only [publicPath, if_neg h, List.mem_append] at mem
    rcases mem with (main | helper) | api
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at main
      rcases main with rfl | rfl | rfl | rfl
      · exact writing entry _ (writeBytes entry (r := contextSlot s) (by simp [contextSlot, allowedWrite]) (fun _ fit => ctxByte entry fit))
      · exact plain entry _
      · exact writing entry _ (stackWrite entry (by decide) (by decide))
      · exact reading entry _ (readWhole entry (slotRegion s) (by simp [slotRegion, allowedRead, loaderData]))
    · cases mode : loader.binding with
      | resolved => simp [mode] at helper
      | unresolved =>
        simp only [mode, List.mem_cons, List.not_mem_nil, or_false] at helper
        rcases helper with rfl | rfl | rfl | rfl | rfl | rfl
        · exact writing entry _ (stackWrite entry (by decide) (by decide))
        · exact plain entry _
        · exact plain entry _
        · exact writing entry _ (stackWrite entry (by decide) (by decide))
        · exact reading entry _ (readWhole entry (binderRegion s) (by simp [binderRegion, allowedRead, loaderData]))
        · exact ⟨by simp, singleton (binderRead entry), singleton (slotWrite entry)⟩
    · simp only [List.mem_singleton] at api
      subst e
      exact ⟨by simp, singleton (stackRead entry (by decide) (by decide)), by simp⟩

theorem publicTail_granted {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) {e : Observation}
    (mem : e ∈ publicTail s.rip s.regs.rsp) : Granted g s e := by
  simp only [publicTail, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain entry _
  · exact plain entry _
  · exact reading entry _ (stackRead entry (by decide) (by decide))
  · exact reading entry _ (stackRead entry (by decide) (by decide))
  · exact reading entry _ (stackRead entry (by decide) (by decide))
  · exact reading entry _ (stackRead entry (by decide) (by decide))
  · exact reading entry _ (stackRead entry (by decide) (by decide))
  · exact reading entry _ (stackRead entry (by decide) (by decide))
  · exact reading entry _ (readWhole entry (returnSlot s) (by simp [allowedRead]))

end Discv5.ShellClose.X86_64.MacOS
