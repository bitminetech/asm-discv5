import ImportedProofs.Discv5ChallengeNew.X86_64.CopyCall
import Equal.Discv5RandomX86_64

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)

inductive DrawSite
  | iv | idNonce

def DrawSite.offset (site : DrawSite) : Nat :=
  match site with
  | .iv => 72
  | .idNonce => 111

def DrawSite.resume (site : DrawSite) : Nat :=
  match site with
  | .iv => 94
  | .idNonce => 171

def DrawSite.destination (site : DrawSite) (s : Cpu) : Region :=
  part (writtenSlot s) site.offset 16

theorem DrawSite.fit (site : DrawSite) : site.offset + 16 ≤ 135 := by cases site <;> decide

theorem DrawSite.valid {s : Cpu} {sha d a} (entry : Entry s sha d a) (site : DrawSite) :
    (site.destination s).Valid :=
  part_valid (written_slot_valid entry) (by have := site.fit; change site.offset < 135; omega) site.fit

theorem DrawSite.written {s : Cpu} {sha d a} (entry : Entry s sha d a) (site : DrawSite)
    {p : Val} (inside : (site.destination s).Contains p) : Written s p :=
  slot_part_written entry (by decide : 0 < 16) site.fit inside

theorem DrawSite.in_slot {s : Cpu} {sha d a} (entry : Entry s sha d a) (site : DrawSite)
    {p : Val} (inside : (site.destination s).Contains p) : (slotLoan s).Contains p := by
  have fit := site.fit
  exact part_contained entry.slotValid (offset := site.offset) (length := 16)
    (by change site.offset < 136; omega) (by change site.offset + 16 ≤ 136; omega) inside

def randomCode (s : Cpu) : Region := Random.X86_64.program (randomBase s.rip)
def randomStack (s : Cpu) : Region := ⟨(stackBytes s).base, 664⟩

structure RandomCall (site : DrawSite) (s u : Cpu) : Prop where
  frame : Frame s u.mem
  pc : u.rip = randomBase s.rip
  sp : u.regs.rsp = (callSlot s).base
  live : u.ms = none
  forward : u.flags.df = false
  state : u.regs.rdi = root s
  destination : u.regs.rsi = (site.destination s).base
  length : u.regs.rdx.toNat = 16
  link : u.mem.readSize .q u.regs.rsp = s.rip + BitVec.ofNat 64 site.resume

theorem RandomCall.stack_eq {site : DrawSite} {s u : Cpu} (call : RandomCall site s u) :
    Discv5.Reseed.X86_64.privateStack u = randomStack s := by
  simp only [Discv5.Reseed.X86_64.privateStack, Regs.get, call.sp, callSlot, randomStack, stackBytes]
  congr 1
  bv_omega

theorem RandomCall.key_eq {site : DrawSite} {s u : Cpu} (call : RandomCall site s u) :
    Random.X86_64.keyState u = keyBytes s := by
  simp only [Random.X86_64.keyState, keyBytes, keyAddress, Regs.get, call.state]

theorem RandomCall.counter_eq {site : DrawSite} {s u : Cpu} (call : RandomCall site s u) :
    Random.X86_64.countState u = counterBytes s := by
  simp only [Random.X86_64.countState, counterBytes, counterAddress, Regs.get, call.state]

theorem RandomCall.output_eq {site : DrawSite} {s u : Cpu} (call : RandomCall site s u) :
    Random.X86_64.output u = site.destination s := by
  simp only [Random.X86_64.output, Regs.get, call.destination, call.length]
  cases site <;> rfl

theorem RandomCall.return_eq {site : DrawSite} {s u : Cpu} (call : RandomCall site s u) :
    Discv5.Reseed.X86_64.originalReturn u = callSlot s := by
  simp only [Discv5.Reseed.X86_64.originalReturn, Regs.get, call.sp, callSlot]

theorem random_stack_in {s : Cpu} {p : Val} (within : (randomStack s).Contains p) :
    (stackBytes s).Contains p := by
  change (stackBytes s).base.toNat ≤ p.toNat ∧ p.toNat < (stackBytes s).base.toNat + 664 at within
  change (stackBytes s).base.toNat ≤ p.toNat ∧ p.toNat < (stackBytes s).base.toNat + 728
  omega

theorem random_stack_disjoint {s : Cpu} {sha d a} (entry : Entry s sha d a) :
    (randomStack s).Disjoint (callSlot s) := by
  intro p hit
  have floor := entry.frameAvailable
  obtain ⟨low, high⟩ := hit
  change (s.regs.rsp - 728#64).toNat ≤ p.toNat ∧
    p.toNat < (s.regs.rsp - 728#64).toNat + 664 at low
  change (s.regs.rsp - 64#64).toNat ≤ p.toNat ∧
    p.toNat < (s.regs.rsp - 64#64).toNat + 8 at high
  rw [BitVec.toNat_sub_of_le (show (728#64).toNat ≤ s.regs.rsp.toNat from floor)] at low
  rw [BitVec.toNat_sub_of_le (show (64#64).toNat ≤ s.regs.rsp.toNat from by change 64 ≤ _; omega)] at high
  simp only [show (728#64).toNat = 728 by rfl, show (64#64).toNat = 64 by rfl] at low high
  omega

theorem Frame.randomLoaded {s : Cpu} {m : Mem} {sha d a}
    (entry : Entry s sha d a) (frame : Frame s m) : Random.X86_64.Loaded (randomBase s.rip) d m := by
  intro i inside
  have member : randomCode s ∈ codeRegions s sha := by simp [randomCode, codeRegions]
  have region := caller_region_contains_offset _ (entry.codeValid _ member) i inside
  exact (frame.shared entry (shared_code member region)).trans (entry.random i inside)

theorem Frame.shaLoaded {s : Cpu} {m : Mem} {sha d a}
    (entry : Entry s sha d a) (frame : Frame s m) : ImageLoaded sha m := by
  intro i inside
  have member : imageRegion sha ∈ codeRegions s sha := by simp [codeRegions]
  have region := caller_region_contains_offset _ (entry.codeValid _ member) i inside
  exact (frame.shared entry (shared_code member region)).trans (entry.shaLoaded i inside)

theorem RandomCall.exclusive {site : DrawSite} {s u : Cpu} {sha d a}
    (entry : Entry s sha d a) (call : RandomCall site s u) {p : Val}
    (inside : (Random.X86_64.scope (randomBase s.rip) sha u).exclusive p) :
    (scope s sha).exclusive p := by
  rcases inside with stack | count | out
  · rw [call.stack_eq] at stack
    exact ⟨stackBytes s, by simp, random_stack_in stack⟩
  · rw [call.counter_eq] at count
    exact ⟨counterBytes s, by simp, count⟩
  · rw [call.output_eq] at out
    exact written_exclusive (site.written entry out)

theorem RandomCall.shared {site : DrawSite} {s u : Cpu} {sha d a}
    (entry : Entry s sha d a) (call : RandomCall site s u) {p : Val}
    (inside : (Random.X86_64.scope (randomBase s.rip) sha u).shared p) :
    (scope s sha).protected p := by
  rcases inside with own | digest | link | key
  · exact .inl (shared_code (r := randomCode s) (by simp [randomCode, codeRegions]) own)
  · exact .inl (shared_code (r := imageRegion sha) (by simp [codeRegions]) digest)
  · rw [call.return_eq] at link
    exact .inr ⟨stackBytes s, by simp, call_slot_within entry link⟩
  · rw [call.key_eq] at key
    exact .inl (shared_data (r := keyBytes s) (by simp [dataRegions]) key)

theorem random_entry {site : DrawSite} {s u : Cpu} {sha d a}
    (entry : Entry s sha d a) (call : RandomCall site s u) :
    Random.X86_64.Entry (randomBase s.rip) sha d u a := by
  have randomMember : randomCode s ∈ codeRegions s sha := by simp [randomCode, codeRegions]
  have shaMember : imageRegion sha ∈ codeRegions s sha := by simp [codeRegions]
  have keyMember : keyBytes s ∈ dataRegions s := by simp [dataRegions]
  have resumeBound : site.resume < extent := by cases site <;> decide
  have returnFits := (child_call_continuation entry resumeBound).1
  have spNat : u.regs.rsp.toNat = s.regs.rsp.toNat - 64 := by
    rw [call.sp]
    change (s.regs.rsp - 64#64).toNat = _
    exact BitVec.toNat_sub_of_le (show (64#64).toNat ≤ s.regs.rsp.toNat from by
      have := entry.frameAvailable
      change 64 ≤ _
      omega)
  have stackFloor : 664 ≤ u.regs.rsp.toNat := by
    have := entry.frameAvailable
    omega
  have aligned : u.regs.rsp.toNat % 16 = 8 := by
    have := entry.stackAligned
    omega
  refine ⟨call.live, call.pc, entry.relocations, call.frame.randomLoaded entry,
    call.frame.shaLoaded entry, call.forward, stackFloor, aligned, ?_,
    entry.codeValid _ randomMember, entry.codeValid _ shaMember, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [call.return_eq]
    exact call_slot_valid entry
  · rw [call.key_eq]
    exact entry.dataValid _ keyMember
  · rw [call.counter_eq]
    exact entry.counterValid
  · rw [call.output_eq]
    exact site.valid entry
  · intro p out into
    have exclusive := call.exclusive entry out
    rcases into with code | shaCode | link | key
    · exact entry.separated p exclusive (shared_code randomMember code)
    · exact entry.separated p exclusive (shared_code shaMember shaCode)
    · rw [call.return_eq] at link
      rcases out with stack | count | output
      · rw [call.stack_eq] at stack
        exact random_stack_disjoint entry p ⟨stack, link⟩
      · rw [call.counter_eq] at count
        exact entry.stackCounter p ⟨call_slot_within entry link, count⟩
      · rw [call.output_eq] at output
        exact entry.stackSlot p ⟨call_slot_within entry link, site.in_slot entry output⟩
    · rw [call.key_eq] at key
      exact entry.separated p exclusive (shared_data keyMember key)
  · intro p pair
    rw [call.counter_eq, call.output_eq] at pair
    exact entry.slotCounter p ⟨site.in_slot entry pair.2, pair.1⟩
  · intro p pair
    rw [call.stack_eq, call.counter_eq] at pair
    exact entry.stackCounter p ⟨random_stack_in pair.1, pair.2⟩
  · intro p pair
    rw [call.stack_eq, call.output_eq] at pair
    exact entry.stackSlot p ⟨random_stack_in pair.1, site.in_slot entry pair.2⟩
  · rintro p (shared | exclusive)
    · exact entry.canonicalBytes p (call.shared entry shared)
    · exact entry.canonicalBytes p (.inr (call.exclusive entry exclusive))
  · exact call.link ▸ entry.canonicalBytes _ (.inl returnFits)
  · rintro p ((code | shaCode | link | key) | stack | count)
    · exact entry.readable p ⟨randomCode s, by simp [randomMember], code⟩
    · exact entry.readable p ⟨imageRegion sha, by simp [shaMember], shaCode⟩
    · rw [call.return_eq] at link
      exact entry.readable p ⟨stackBytes s, by simp, call_slot_within entry link⟩
    · rw [call.key_eq] at key
      exact entry.readable p ⟨keyBytes s, by simp [keyMember], key⟩
    · rw [call.stack_eq] at stack
      exact entry.readable p ⟨stackBytes s, by simp, random_stack_in stack⟩
    · rw [call.counter_eq] at count
      exact entry.readable p ⟨counterBytes s, by simp, count⟩
  · exact fun p hit => entry.writable p (call.exclusive entry hit)
  · rintro p (own | digest)
    · exact entry.executable p ⟨_, randomMember, own⟩
    · exact entry.executable p ⟨_, shaMember, digest⟩

theorem RandomCall.loaded_key {site : DrawSite} {s u : Cpu} {sha d a}
    (entry : Entry s sha d a) (call : RandomCall site s u) :
    Random.X86_64.initialKey u = (input s).randomKey := by
  funext i
  unfold Random.X86_64.initialKey
  rw [call.key_eq]
  exact call.frame.readData entry (r := keyBytes s) (by simp [dataRegions]) i.isLt

theorem random_result {site : DrawSite} {s u t : Cpu} {sha d a} {events}
    (entry : Entry s sha d a) (call : RandomCall site s u)
    (actual : Random.X86_64.Completed (randomBase s.rip) sha d a u t events) :
    Frame s t.mem ∧
    t.mem.readSize .q (counterAddress s) = u.mem.readSize .q (counterAddress s) + 1#64 ∧
    ∀ i < 16, t.mem.read ((site.destination s).base + BitVec.ofNat 64 i) =
      (Random.Reference.outputByte (input s).randomKey (u.mem.readSize .q (counterAddress s)) i).toBitVec := by
  have valid := random_entry entry call
  have function := (_root_.X86_64.discv5_random.equal.reference _ _ _ _ _ _ _ valid actual)
  have memory := (_root_.X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ valid actual).1
  unfold Random.X86_64.Functional Random.X86_64.initialCounter at function
  rw [call.counter_eq, call.output_eq, call.loaded_key entry] at function
  refine ⟨?_, ?_, ?_⟩
  · intro p outside
    refine (memory p ?_ ?_ ?_).trans (call.frame p outside)
    · rw [call.stack_eq]
      exact fun hit => outside ⟨stackBytes s, by simp, random_stack_in hit⟩
    · rw [call.counter_eq]
      exact fun hit => outside ⟨counterBytes s, by simp, hit⟩
    · rw [call.output_eq]
      exact fun hit => outside (site.written entry hit)
  · simpa [counterBytes, DrawSite.destination, part, Random.Reference.finalCounter,
      Random.Reference.blockCount] using function.1
  · exact function.2

private theorem random_serial_audited {base sha d a} {original s t : Cpu} {events : List Event}
    (serial : Random.X86_64.Serial base sha d original a s events t) :
    Random.X86_64.Audited (Random.X86_64.scope base sha original) events := by
  induction serial with
  | done => simp [Random.X86_64.Audited]
  | localRun _ grants _ rest => exact Random.X86_64.audited_append grants rest
  | digestRun _ grants _ rest => exact Random.X86_64.audited_append grants rest

theorem random_access {site : DrawSite} {s u t : Cpu} {sha d a} {events}
    (entry : Entry s sha d a) (call : RandomCall site s u)
    (actual : Random.X86_64.Completed (randomBase s.rip) sha d a u t events) :
    Random.X86_64.Audited (scope s sha) events := by
  have valid := random_entry entry call
  have serial := (_root_.X86_64.discv5_random.equal.effects _ _ _ _ _ _ _ valid actual).1
  intro e member
  have grant := random_serial_audited serial e member
  refine ⟨?_, ?_, grant.2.2.1, grant.2.2.2⟩
  · intro p read
    rcases grant.1 p read with shared | exclusive
    · exact call.shared entry shared
    · exact .inr (call.exclusive entry exclusive)
  · intro p write
    exact call.exclusive entry (grant.2.1 p write)

end Discv5.ChallengeNew.X86_64
