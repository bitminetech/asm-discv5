import ImportedProofs.Discv5ReseedRISCV64.Trace

namespace Discv5.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site Encoding)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

/-- An admitted observation binds the raw virtual address to the translated
ordinary backing, explicit permissions and the complete byte extent. -/
def ObservationGranted (layout : TranslatedMemory) (m : RegisterMachine)
    (s : CPU) (bytes : Nat) : Access → Prop
  | .fetch a n => s.mem.canExec a n = true ∧ VirtualRead layout m s.mem a n (.InstructionFetch ())
  | .read a w => (Access.read a w).permitted s.mem = true ∧
      VirtualRead layout (setNextPC m (s.advance bytes).pc) s.mem a w.bytes (.Load .Data)
  | .write a w => (Access.write a w).permitted s.mem = true ∧
      OrdinaryScalarWrite (setNextPC m (s.advance bytes).pc) a (layout.backing a) w ∧
      layout.StoreSpan a (layout.backing a) w.bytes

theorem grantData {layout : TranslatedMemory} {m : RegisterMachine}
    {s : CPU} {bytes : Nat} {op : Op} (valid : validOperands op = true)
    (data : VirtualData layout (setNextPC m (s.advance bytes).pc) s)
    (permitted : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    ∀ a ∈ op.accesses s, ObservationGranted layout m s bytes a := by
  intro a observed
  have perm := permitted a observed
  cases op <;> simp only [Op.accesses,List.mem_singleton,List.not_mem_nil] at observed
  case load w d b imm =>
    subst a
    have immField : (imm.setWidth 12).signExtend 64 = imm := beq_iff_eq.mp valid
    have grant := data.load b (imm.setWidth 12) w
    rw [immField] at grant
    exact ⟨perm,(grant perm).2⟩
  case store w r b imm =>
    subst a
    have immField : (imm.setWidth 12).signExtend 64 = imm := beq_iff_eq.mp valid
    have grant := data.store b (imm.setWidth 12) w
    rw [immField] at grant
    exact ⟨perm,(grant perm).2⟩

theorem grantFetches {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {width : Nat} (fetch : FetchAuthority layout m s) (exec : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0)
    (long : width ≠ 2 → isRVC (s.mem.read16 s.pc) = false) :
    ∀ a ∈ fetchGranules s.pc width, ObservationGranted layout m s width a := by
  intro a observed
  by_cases aligned : s.pc.toNat % 4 = 0
  · simp only [fetchGranules,if_pos aligned,List.mem_singleton] at observed
    subst a
    have permitted := exec.word (by simpa [Discv5.RISCV64.LinuxRAM.word_aligned_of_toNat] using aligned)
    exact ⟨permitted,fetch _ _ (.inr rfl) aligned permitted⟩
  · have unaligned : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      simpa [Discv5.RISCV64.LinuxRAM.word_aligned_of_toNat] using aligned
    by_cases short : width = 2
    · simp only [fetchGranules,if_neg aligned,if_pos short,List.mem_singleton] at observed
      subst a
      exact ⟨exec.low unaligned, fetch _ _ (.inl rfl) even (exec.low unaligned)⟩
    · simp only [fetchGranules,if_neg aligned,if_neg short,List.mem_cons,List.not_mem_nil,or_false] at observed
      rcases observed with rfl | rfl
      · exact ⟨exec.low unaligned,fetch _ _ (.inl rfl) even (exec.low unaligned)⟩
      · have permitted := exec.high unaligned (long short)
        exact ⟨permitted,fetch _ _ (.inl rfl) (nextHalfEven _ even) permitted⟩

theorem grantLocalFetches {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {which : LinkedImage} {base : Addr} {site : Site}
    (member : site ∈ sites which) (loaded : WrapperLoaded which base s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (fetch : FetchAuthority layout m s) (exec : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0) :
    ∀ a ∈ fetchGranules s.pc site.encoding.width, ObservationGranted layout m s site.encoding.width a := by
  apply grantFetches fetch exec even
  intro long
  have word := fetchWord member loaded
  rw [←pc] at word
  cases encoding : site.encoding with
  | compressed low =>
    simp [encoding, Encoding.width] at long
  | base full =>
    rw [encoding] at word
    cases h : isRVC (s.mem.read16 s.pc)
    · rfl
    · rw [instructionBits,h,if_pos rfl] at word
      cases word

theorem grantFullFetches {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {width : Nat} (fetch : FetchAuthority layout m s) (exec : s.mem.canExec s.pc 4 = true) (even : s.pc.toNat % 2 = 0) :
    ∀ a ∈ fetchGranules s.pc width, ObservationGranted layout m s width a := by
  intro a observed
  have low : s.mem.canExec s.pc 2 = true := by
    simpa using subExec s.mem s.pc exec 0 (by decide)
  have high : s.mem.canExec (s.pc + 2#64) 2 = true :=
    subExec s.mem s.pc exec 2 (by decide)
  by_cases aligned : s.pc.toNat % 4 = 0
  · simp only [fetchGranules,if_pos aligned,List.mem_singleton] at observed
    subst a
    exact ⟨exec,fetch _ _ (.inr rfl) aligned exec⟩
  · by_cases short : width = 2
    · simp only [fetchGranules,if_neg aligned,if_pos short,List.mem_singleton] at observed
      subst a
      exact ⟨low,fetch _ _ (.inl rfl) even low⟩
    · simp only [fetchGranules,if_neg aligned,if_neg short,List.mem_cons,List.not_mem_nil,or_false] at observed
      rcases observed with rfl | rfl
      · exact ⟨low,fetch _ _ (.inl rfl) even low⟩
      · exact ⟨high,fetch _ _ (.inl rfl) (nextHalfEven _ even) high⟩

theorem grantSHAObservations {layout : TranslatedMemory} {m : RegisterMachine}
    {s : CPU} {i : Instruction} {base : Addr} (decoded : decodeAt (s.pc-base).toNat = some i)
    (boundary : (s.pc-base).toNat ∈ shaStarts)
    (fits : base.toNat + Crypto.RISCV64.image.size ≤ 2^64) (aligned : base.toNat % 8 = 0)
    (exec : s.mem.canExec base (codeEnd + 2) = true)
    (fetch : FetchAuthority layout m s) (data : VirtualData layout (setNextPC m (s.advance i.bytes).pc) s)
    (allowed : (i.observations s).all (Access.permitted s.mem) = true) :
    ∀ a ∈ (i.observations s).flatMap nativeObservation, ObservationGranted layout m s i.bytes a := by
  intro a seen
  change a ∈ (Access.fetch s.pc i.bytes :: i.op.accesses s).flatMap nativeObservation at seen
  simp only [List.flatMap_cons,List.mem_append] at seen
  rcases seen with execute | memory
  · exact grantFullFetches fetch (pathFetchPermission decoded fits aligned exec).2
      (pathFetchPermission decoded fits aligned exec).1 _ execute
  · obtain ⟨raw,known,hw⟩ := List.mem_flatMap.mp memory
    have permission : ∀ b ∈ i.op.accesses s, b.permitted s.mem = true :=
      fun b hb => List.all_eq_true.mp allowed b (List.mem_cons_of_mem _ hb)
    have cannotFetch : ∀ pc width, Access.fetch pc width ∉ i.op.accesses s := by
      intro pc width
      cases i.op <;> simp [Op.accesses]
    cases raw with
    | fetch pc width => exact (cannotFetch pc width known).elim
    | read addr w =>
      simp only [nativeObservation,List.mem_singleton] at hw
      subst a
      exact grantData (sha_site boundary decoded).1 data permission _ known
    | write addr w =>
      simp only [nativeObservation,List.mem_singleton] at hw
      subst a
      exact grantData (sha_site boundary decoded).1 data permission _ known

end Discv5.Reseed.RISCV64
