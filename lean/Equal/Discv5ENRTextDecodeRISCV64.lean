import Requirements.Discv5ENRTextDecodeRISCV64

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

private theorem grants {p : Placement} {s t : Machine} {base input output link : Address}
    {events : List PublicAccess} (entry : Entry p s base input output link)
    (returned : Completed base link s t events) : TraceGranted p s base input output events := by
  rw [platform_public_trace entry.toPlatformEntry returned]
  exact canonical_trace_granted entry.toPlatformEntry

private theorem observed_equal {p q : Placement} {s t s' t' : Machine}
    {base input output link base' input' output' link' : Address} {events events' : List PublicAccess}
    (entry : Entry p s base input output link) (entry' : Entry q s' base' input' output' link')
    (same : PublicInputs.ofCall p s base input output link = PublicInputs.ofCall q s' base' input' output' link')
    (returned : Completed base link s t events) (returned' : Completed base' link' s' t' events') :
    events = events' := by
  rw [platform_public_trace entry.toPlatformEntry returned,platform_public_trace entry'.toPlatformEntry returned',same]

private theorem leased_byte {p : Placement} {s : Machine} {base input output : Address}
    {event : PublicAccess} (leased : AccessGranted p s base input output event)
    (access : Address × Nat) (member : access ∈ architecturalAccesses event) (i : Nat) (inside : i < access.2) :
    LeasedAddress p s base input output (access.1 + BitVec.ofNat 64 i) := by
  unfold architecturalAccesses at member
  rcases List.mem_append.mp member with events | writing
  · rcases List.mem_append.mp events with fetch | reading
    · exact .inl (leased.fetch access fetch i inside)
    · have some : event.read = some access := by simpa using reading
      rcases leased.read _ _ some with src | dest | stack
      · exact .inr (.inl (src i inside))
      · exact .inr (.inr (.inl (dest i inside)))
      · exact .inr (.inr (.inr (stack i inside)))
  · have some : event.write = some access := by simpa using writing
    rcases leased.write _ _ some with dest | stack
    · exact .inr (.inr (.inl (dest i inside)))
    · exact .inr (.inr (.inr (stack i inside)))

theorem verified : EqualStatement where
  reference := by
    intro p s t base input output link events entry returned
    obtain ⟨_,status,mem,_,_,_⟩ := platform_return_facts entry.toPlatformEntry returned
    exact ⟨status,mem⟩
  abi := by
    intro p s t base input output link events entry returned
    obtain ⟨sp,_,_,saved,ram,_⟩ := platform_return_facts entry.toPlatformEntry returned
    exact ⟨returned.2.1,sp,saved,ram.registers .x3 rfl,ram.registers .x4 rfl,
      (ram.registers .cur_privilege rfl).trans entry.platform.user⟩
  memorySafety := by
    intro p s t base input output link events entry returned
    obtain ⟨_,_,mem,_,_,_⟩ := platform_return_facts entry.toPlatformEntry returned
    exact ⟨grants entry returned,fun a stack record => terminal_memory_frame (base:=base) mem a stack record⟩
  termination := by
    intro p s base input output link entry
    obtain ⟨events,t,bound,returned,_,_,_,_,_⟩ := platform_complete entry.toPlatformEntry
    exact ⟨t,events,returned,bound,fun _ _ other => other.unique returned⟩
  concurrency := by
    intro p s t base input output link events writes entry returned peers e member access used i fits w peer
    have allowed := leased_byte (grants entry returned e member) access used i fits
    have eq := platform_public_trace entry.toPlatformEntry returned
    have projected := entry.contiguous e (eq ▸ member) access used i fits
    intro interferes
    apply peers w peer _ allowed
    exact interferes.symm.trans projected.symm
  publicTrace := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ entry entry' same ret ret'
    exact observed_equal entry entry' same ret ret'
  disclosure := by
    intro p q s t s' t' base input output link base' input' output' link' events events' entry entry' same ret ret'
    have pc := congrArg PublicInputs.continuation same
    have result : resultOfCall p s input output = resultOfCall q s' input' output' :=
      congrArg (fun pub : PublicInputs => ethLibReference pub.bytes pub.capacity) same
    obtain ⟨_,r,_,_,_,_⟩ := platform_return_facts entry.toPlatformEntry ret
    obtain ⟨_,r',_,_,_,_⟩ := platform_return_facts entry'.toPlatformEntry ret'
    exact ⟨observed_equal entry entry' same ret ret',ret.2.1.trans ((congrArg some pc).trans ret'.2.1.symm),
      r.trans ((congrArg (fun result : Result => some result.status) result).trans r'.symm),result⟩
  timing := by
    intro cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ entry entry' same ret ret'
    exact congrArg (traceCost cost) (observed_equal entry entry' same ret ret')
  effects := by
    refine ⟨image_leaf,?_⟩
    intro p s t base input output link events entry returned
    exact (platform_return_facts entry.toPlatformEntry returned).2.2.2.2.1

end Discv5.ENRTextDecode.RISCV64

theorem RISCV64.discv5_enr_text_decode.equal : Discv5.ENRTextDecode.RISCV64.EqualStatement :=
  Discv5.ENRTextDecode.RISCV64.verified
