import ImportedProofs.Discv5ChallengeNew.X86_64.Memory
import Equal.Discv5CopyX86_64

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.X86_64 (read_word_congr)

def copyGrants (a : Authority) : Copy.X86_64.Grants :=
  ⟨a.executable, a.readable, a.writable⟩

def copyCode (s : Cpu) : Region := ⟨copyBase s.rip, Copy.Image.x86_64.length⟩
def wrapperCode (s : Cpu) : Region := ⟨s.rip, extent⟩
def callSlot (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 8⟩

inductive CopySite
  | sender | endpoint | protocol | nonce

def CopySite.source (kind : CopySite) (s : Cpu) : Region :=
  match kind with
  | .sender => senderBytes s
  | .endpoint => endpointBytes s
  | .protocol => protocolBytes s.rip
  | .nonce => nonceBytes s

def CopySite.offset (kind : CopySite) : Nat :=
  match kind with
  | .sender => 0
  | .endpoint => 32
  | .protocol => 88
  | .nonce => 97

def CopySite.resume (kind : CopySite) : Nat :=
  match kind with
  | .sender => 48
  | .endpoint => 66
  | .protocol => 115
  | .nonce => 144

def CopySite.destination (kind : CopySite) (s : Cpu) : Region :=
  part (writtenSlot s) kind.offset (kind.source s).bytes

theorem CopySite.source_member (kind : CopySite) (s : Cpu) :
    kind.source s ∈ dataRegions s := by
  cases kind <;> simp [CopySite.source, dataRegions]

theorem CopySite.offset_fit (kind : CopySite) :
    kind.offset < 135 := by cases kind <;> decide

theorem CopySite.destination_fit (kind : CopySite) (s : Cpu) :
    kind.offset + (kind.source s).bytes ≤ 135 := by cases kind <;> simp [CopySite.offset, CopySite.source, senderBytes, endpointBytes, protocolBytes, nonceBytes]

theorem CopySite.destination_nonempty (kind : CopySite) (s : Cpu) :
    0 < (kind.source s).bytes := by cases kind <;> simp [CopySite.source, senderBytes, endpointBytes, protocolBytes, nonceBytes]

theorem CopySite.written {s : Cpu} {sha d a} (entry : Entry s sha d a) (kind : CopySite)
    {p : Val} (inside : (kind.destination s).Contains p) : Written s p :=
  slot_part_written entry (kind.destination_nonempty s) (kind.destination_fit s) inside

theorem CopySite.in_slot {s : Cpu} {sha d a} (entry : Entry s sha d a) (kind : CopySite)
    {p : Val} (inside : (kind.destination s).Contains p) : (slotLoan s).Contains p := by
  apply part_contained entry.slotValid (offset := kind.offset) (length := (kind.source s).bytes)
  · have := kind.offset_fit
    change kind.offset < 136
    omega
  · have := kind.destination_fit s
    change kind.offset + (kind.source s).bytes ≤ 136
    omega
  · exact inside

structure CopyCall (kind : CopySite) (s u : Cpu) : Prop where
  frame : Frame s u.mem
  pc : u.rip = copyBase s.rip
  sp : u.regs.rsp = (callSlot s).base
  live : u.ms = none
  forward : u.flags.df = false
  sourceArg : u.regs.rsi = (kind.source s).base
  destinationArg : u.regs.rdi = (kind.destination s).base
  lengthArg : u.regs.rdx.toNat = (kind.source s).bytes
  link : Copy.X86_64.continuation u = s.rip + BitVec.ofNat 64 kind.resume

theorem Frame.copyLoaded {s : Cpu} {m : Mem} {sha d a}
    (entry : Entry s sha d a) (frame : Frame s m) :
    Copy.X86_64.ImageLoaded (copyBase s.rip) m := by
  unfold Copy.X86_64.ImageLoaded
  apply Eq.trans _ entry.copy
  unfold Copy.X86_64.memoryImage
  apply List.map_congr_left
  intro i hit
  have member : copyCode s ∈ codeRegions s sha := by simp [copyCode, codeRegions]
  have inside := caller_region_contains_offset _ (entry.codeValid _ member) i (List.mem_range.mp hit)
  exact congrArg UInt8.ofBitVec (frame.shared entry (shared_code member inside))

theorem CopyCall.source_eq {kind : CopySite} {s u : Cpu} (call : CopyCall kind s u) :
    Copy.X86_64.source u = ⟨(kind.source s).base, (kind.source s).bytes⟩ := by
  simp [Copy.X86_64.source, call.sourceArg, call.lengthArg]

theorem CopyCall.destination_eq {kind : CopySite} {s u : Cpu} (call : CopyCall kind s u) :
    Copy.X86_64.destination u = ⟨(kind.destination s).base, (kind.source s).bytes⟩ := by
  simp [Copy.X86_64.destination, call.destinationArg, call.lengthArg]

theorem copy_entry {kind : CopySite} {s u : Cpu} {sha d a}
    (entry : Entry s sha d a) (call : CopyCall kind s u) :
    Copy.X86_64.Entry (copyGrants a) u := by
  have resident : copyCode s ∈ codeRegions s sha := by simp [copyCode, codeRegions]
  have source := kind.source_member s
  have destValid : (kind.destination s).Valid :=
    part_valid (written_slot_valid entry) kind.offset_fit (kind.destination_fit s)
  have resumeFit : kind.resume < extent := by cases kind <;> decide
  have returned := child_call_continuation entry resumeFit
  have land := caller_region_contains_offset (wrapperCode s)
    (entry.codeValid _ (by simp [wrapperCode, codeRegions])) _ resumeFit
  have code (p : Val) : (Copy.X86_64.code u).Contains p ↔ (copyCode s).Contains p := by
    rw [Copy.X86_64.code, call.pc]; rfl
  have stack (p : Val) : (Copy.X86_64.stack u).Contains p ↔ (callSlot s).Contains p := by
    rw [Copy.X86_64.stack, call.sp]; rfl
  have input (p : Val) : (Copy.X86_64.source u).Contains p ↔ (kind.source s).Contains p := by
    rw [call.source_eq]; rfl
  have output (p : Val) : (Copy.X86_64.destination u).Contains p ↔ (kind.destination s).Contains p := by
    rw [call.destination_eq]
    cases kind <;> rfl
  have sharedSource {p : Val} (read : (Copy.X86_64.source u).Contains p) :
      (scope s sha).shared p := shared_data source ((input p).mp read)
  have writableDest {p : Val} (write : (Copy.X86_64.destination u).Contains p) :
      (scope s sha).exclusive p := written_exclusive (kind.written entry ((output p).mp write))
  have stackIn {p : Val} (within : (Copy.X86_64.stack u).Contains p) : (stackBytes s).Contains p :=
    call_slot_within entry ((stack p).mp within)
  refine ⟨?_, call.live, call.forward, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [call.pc]
    exact call.frame.copyLoaded entry
  · rw [Copy.X86_64.code, call.pc]
    exact entry.codeValid _ resident
  · rw [call.source_eq]
    exact entry.dataValid _ source
  · rw [call.destination_eq]
    exact destValid
  · rw [Copy.X86_64.stack, call.sp]
    exact call_slot_valid entry
  · exact fun p read write => entry.separated p (writableDest write) (sharedSource read)
  · exact fun p read write =>
      entry.separated p (writableDest write) (shared_code resident ((code p).mp read))
  · exact fun p onStack write =>
      entry.stackSlot p ⟨stackIn onStack, kind.in_slot entry ((output p).mp write)⟩
  · rw [call.sp]
    have floor := entry.frameAvailable
    change (s.regs.rsp - 64#64).toNat % 16 = 8
    rw [BitVec.toNat_sub_of_le (show (64#64).toNat ≤ s.regs.rsp.toNat by change 64 ≤ _; omega)]
    change (s.regs.rsp.toNat - 64) % 16 = 8
    have align := entry.stackAligned
    omega
  · rw [call.link]
    exact entry.canonicalBytes _ (.inl returned.1)
  · rw [call.link, code]
    have separate : (wrapperCode s).Disjoint (copyCode s) :=
      (List.pairwise_cons.mp entry.codeSeparate).1 _ (by simp [copyCode])
    exact fun placed => separate _ ⟨land, placed⟩
  · rw [call.link]
    exact returned.2
  · exact fun p read => entry.executable p ⟨_, resident, (code p).mp read⟩
  · exact fun p read => entry.readable p ⟨_, by simp [source], (input p).mp read⟩
  · exact fun p read => entry.readable p ⟨_, by simp, stackIn read⟩
  · exact fun p write => entry.writable p (writableDest write)

def copyAccess (o : Copy.X86_64.Observation) : AccessEvent where
  reads p := (∃ i < o.width, p = o.fetch + BitVec.ofNat 64 i) ∨
    ∃ a n, o.read = some (a, n) ∧ ∃ i < n, p = a + BitVec.ofNat 64 i
  writes p := o.write = some p
  releases _ := False
  changesProtection _ := False

theorem copy_access {kind : CopySite} {s u t : Cpu} {sha d a} {events}
    (entry : Entry s sha d a) (call : CopyCall kind s u)
    (actual : Copy.X86_64.Completed u t events) (o : Copy.X86_64.Observation)
    (seen : o ∈ events) : CallAccess (scope s sha) (copyAccess o) := by
  have grant := (_root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ (copy_entry entry call) actual).1 o seen
  have resident : copyCode s ∈ codeRegions s sha := by simp [copyCode, codeRegions]
  refine ⟨?_, ?_, fun _ bad => bad.elim, fun _ bad => bad.elim⟩
  · rintro p (⟨i, bound, rfl⟩ | ⟨addr, len, event, i, bound, rfl⟩)
    · have code := (grant.1 i bound).1
      rw [Copy.X86_64.code, call.pc] at code
      exact .inl (shared_code resident code)
    · rcases (grant.2.1 addr len event i bound).1 with source | stack
      · rw [call.source_eq] at source
        exact .inl (shared_data (kind.source_member s) source)
      · rw [Copy.X86_64.stack, call.sp] at stack
        exact .inr ⟨stackBytes s, by simp, call_slot_within entry stack⟩
  · intro p wrote
    have output := (grant.2.2 p wrote).1
    rw [call.destination_eq] at output
    have inside : (kind.destination s).Contains p := by cases kind <;> exact output
    exact written_exclusive (kind.written entry inside)

theorem copy_result {kind : CopySite} {s u t : Cpu} {sha d a} {events}
    (entry : Entry s sha d a) (call : CopyCall kind s u)
    (actual : Copy.X86_64.Completed u t events) :
    Frame s t.mem ∧
    Copy.X86_64.readBytes t.mem (kind.destination s).base (kind.source s).bytes =
      Copy.reference (Copy.X86_64.readBytes u.mem (kind.source s).base (kind.source s).bytes) ∧
    t.regs.rax = (kind.destination s).base + BitVec.ofNat 64 (kind.source s).bytes := by
  have valid := copy_entry entry call
  obtain ⟨output, address⟩ := _root_.X86_64.discv5_copy.equal.reference _ _ _ _ valid actual
  have writes := (_root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ valid actual).2
  refine ⟨?_, ?_, ?_⟩
  · intro p outside
    apply (writes p ?_).trans (call.frame p outside)
    intro placed
    apply outside
    apply kind.written entry
    rw [call.destination_eq] at placed
    cases kind <;> exact placed
  · simpa only [call.destinationArg, call.sourceArg, call.lengthArg] using output
  · rw [address, call.destinationArg, ← call.lengthArg]
    simp

end Discv5.ChallengeNew.X86_64
