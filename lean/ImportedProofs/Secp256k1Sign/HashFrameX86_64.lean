import ImportedProofs.Secp256k1Sign.ComposeX86_64
import Proofs.Discv5IDVerifyX86HashFrame

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (digestSetup digest_setup_effect copySetup copy_setup_effect read8_to_octets)


open X86
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (DataByte byteView)
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Bucket.X86_64 (read_write_word)

private abbrev digestEdge : Edge := .digest

def hashAddress (layout : LinkLayout) (base : Val) : Val :=
  base + BitVec.ofInt 64 (digestEdge.destinationOffset layout)


theorem hash_matches_preimage {input : Input} {s out : Cpu}
    (digest : Discv5.Hash.X86_64.digestMatches s out 155) (selected : s.regs.get .rcx = 0#64)
    (payload : (Discv5.Hash.X86_64.messageAt s 155).bytes = input.preimage) :
    memoryBytes32 (byteView out.mem) (s.regs.get .rdx) = input.digest.map UInt8.toBitVec := by
  have bytes := digest.2
  rw [Discv5.Hash.X86_64.reference, if_pos selected] at bytes
  change memoryBytes32 (byteView out.mem) (s.regs.get .rdx) =
    (Crypto.Reference.digest (Discv5.Hash.X86_64.messageAt s 155).bytes).map UInt8.toBitVec at bytes
  rw [payload, linked_digest] at bytes
  exact bytes



open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Environment Event ScheduledExecution)
open Discv5.Hash.X86_64 (AllowedEvent LocalSchedule Prepared DigestExecution Runs Entry allEvents
  messageAt scope selector prefixEvents finalEvents writableStack digestOutput)

open Discv5.IDVerify.X86_64 (scheduled_sha_frame narrowEnvironment)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Hash.X86_64 (modeledABI instructionBound)

theorem scheduled_hash_boundary {base sha keccak : Val} {shaWord keccakWord : UInt32} {s : Cpu}
    {authority : Authority} {outer : BorrowScope}
    (entry : Entry base sha keccak shaWord keccakWord s 155 authority)
    (held : ∀ p, (scope s 155 base sha keccak).protected p → outer.protected p)
    (owned : ∀ p, (scope s 155 base sha keccak).exclusive p → outer.exclusive p)
    (env : Environment outer) (tick : Nat) (input : Input)
    (selector : s.regs.get .rcx = 0#64)
    (preimage : (messageAt s 155).bytes = input.preimage) :
    ∃ out events,
      Runs base sha keccak shaWord keccakWord s out 155 (narrowEnvironment env held owned) tick events ∧
      modeledABI s out ∧ out.ms = none ∧
      memoryBytes32 (byteView out.mem) (s.regs.get .rdx) = input.digest.map UInt8.toBitVec ∧
      (allEvents base sha keccak s 155 events).length ≤ instructionBound s ∧
      (∀ p, outer.protected p → ¬(writableStack s).Contains p → ¬(digestOutput s).Contains p →
        out.mem.read p = s.mem.read p) ∧
      (∀ e ∈ allEvents base sha keccak s 155 events, AllowedEvent outer e) := by
  have verified := _root_.X86_64.discv5_hash.equal
  obtain ⟨serial, events, completed, _, _, bound⟩ :=
    verified.termination.1 base sha keccak shaWord keccakWord s 155 authority entry
  obtain ⟨out, run, abi, digest, live⟩ :=
    (verified.concurrency base sha keccak shaWord keccakWord s serial 155 authority events entry completed).2
      (narrowEnvironment env held owned) tick
  refine ⟨out, events, run, abi, live, hash_matches_preimage digest selector preimage, bound,
    (fun p visible offStack offOutput =>
      scheduled_sha_frame entry run selector p offStack offOutput (fun t cpu => env.keeps t cpu p visible)), ?_⟩
  intro e member
  have access := (run.result entry).2 e member
  exact ⟨fun p hit => held p (access.1 p hit), fun p hit => owned p (access.2.1 p hit),
    access.2.2.1, access.2.2.2⟩

open Crypto.Baseline (KeepsBorrowed)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.X86_64 (callerLink originalInput)
open Discv5.Bucket.X86_64 (read_write_word)

private theorem hash_input_memory {logical : Cpu} {actual : Mem} {outer : BorrowScope}
    {base sha keccak : Val} {n : Nat}
    (valid : (originalInput logical n).Valid)
    (held : ∀ p, (scope logical n base sha keccak).protected p → outer.protected p)
    (kept : KeepsBorrowed outer logical.mem.read actual.read) :
    (messageAt {logical with mem := actual} n).bytes = (messageAt logical n).bytes := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [messageAt, List.toList_toArray]
  apply List.map_congr_left
  intro i member
  have inside := caller_region_contains_offset (originalInput logical n) valid i (List.mem_range.mp member)
  exact congrArg UInt8.ofBitVec (kept _ (held _ (.inl (.inl inside))))


set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem scheduled_hash_call {layout : LinkLayout} {base : Val} {s : Cpu}
    {sha keccak : Val} {shaWord keccakWord : UInt32} {caller callee : Authority} {outer : BorrowScope}
    (pc : s.rip = base + 0x64#64) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base caller)
    (rights : ScopedAuthority outer caller)
    (imageHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (data : DataGrants caller digestSetup s)
    (spill : ∀ p, DataByte ⟨true, (execute digestSetup s).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ caller.writable p)
    (target : canonical (hashAddress layout base) = true)
    (openEntry : let logical := Edge.digest.enter layout base (execute digestSetup s)
      ∀ m : Mem, KeepsBorrowed outer logical.mem.read m.read →
        Entry (hashAddress layout base) sha keccak shaWord keccakWord {logical with mem := m} 155 callee)
    (held : let logical := Edge.digest.enter layout base (execute digestSetup s)
      ∀ p, (scope logical 155 (hashAddress layout base) sha keccak).protected p → outer.protected p)
    (owned : let logical := Edge.digest.enter layout base (execute digestSetup s)
      ∀ p, (scope logical 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p)
    (input : Input)
    (preimage : (messageAt (Edge.digest.enter layout base (execute digestSetup s)) 155).bytes = input.preimage)
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    let ready := execute digestSetup s
    let logical := Edge.digest.enter layout base ready
    let setup := parentTrace digestSetup s ++ [(ready.rip, Edge.digest.branch layout,
      [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]
    ∃ mem out events,
      LinkedSchedule (family base layout) caller env tick {s with mem := actual} setup {logical with mem := mem} ∧
      Runs (hashAddress layout base) sha keccak shaWord keccakWord {logical with mem := mem} out 155
        (narrowEnvironment env held owned) (tick + setup.length) events ∧
      mem.readSize .q (logical.regs.get .rsp) = base + 0x7b#64 ∧
      modeledABI logical out ∧ out.rip = base + 0x7b#64 ∧ out.ms = none ∧
      memoryBytes32 (byteView out.mem) (logical.regs.get .rdx) = input.digest.map UInt8.toBitVec ∧
      (allEvents (hashAddress layout base) sha keccak {logical with mem := mem} 155 events).length ≤ instructionBound logical ∧
      (∀ p, outer.protected p → ¬(writableStack logical).Contains p → ¬(digestOutput logical).Contains p →
        out.mem.read p = logical.mem.read p) ∧
      (∀ e ∈ allEvents (hashAddress layout base) sha keccak {logical with mem := mem} 155 events,
        AllowedEvent outer e) := by
  let ready := execute digestSetup s
  let logical := Edge.digest.enter layout base ready
  have setupEffect := digest_setup_effect s live
  have start := path_replay (digest_setup_supported layout) pc image code data setupEffect.live
  have readyPC : ready.rip = base + BitVec.ofNat 64 Edge.digest.offset := by
    rw [show ready.rip = _ from setupEffect.pc, pc, BitVec.add_assoc]
    rfl
  have readyImage := start.keeps_code ⟨code.code, code.separate⟩ image
  have outerPath := start.append (Edge.digest.replay readyPC setupEffect.live readyImage code spill target)
  obtain ⟨mem, callerRun, kept⟩ :=
    outerPath.scheduled env rights (fun _ i fit => imageHeld i fit) tick actual agree
  let child : Cpu := {logical with mem := mem}
  have entry := openEntry mem kept
  have selector : child.regs.get .rcx = 0#64 := by
    change logical.regs.get .rcx = 0#64
    simp only [logical, Edge.enter, Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ .rcx by decide)]
    exact setupEffect.selector
  have preimageAgree : (messageAt child 155).bytes = (messageAt logical 155).bytes :=
    hash_input_memory entry.regions.inputValid held kept
  have link : mem.readSize .q (logical.regs.get .rsp) = logical.mem.readSize .q (logical.regs.get .rsp) := by
    have word := read_word_of_agreement logical.mem mem (callerLink logical) entry.regions.stackAbove
      (fun p hit => kept p (held _ (.inl (.inr (.inl hit))))) 0 (by change 0 + 8 ≤ 8; decide)
    simpa only [callerLink, BitVec.add_zero] using word
  obtain ⟨out, events, ran, abi, running, hash, bound, frame, access⟩ :=
    scheduled_hash_boundary entry held owned env _ input selector (preimageAgree.trans preimage)
  have modeled : modeledABI logical out := ⟨abi.1.trans link, abi.2⟩
  have resume : logical.mem.readSize .q (logical.regs.get .rsp) = base + 0x7b#64 :=
    read_write_word _ _ _
  exact ⟨mem, out, events, callerRun, ran, link.trans resume, modeled, modeled.1.trans resume, running, hash, bound,
    (fun p seen offStack offOutput => (frame p seen offStack offOutput).trans (kept p seen)), access⟩

end Discv5.IDSign.X86_64
