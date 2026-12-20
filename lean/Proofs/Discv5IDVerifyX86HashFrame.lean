import Proofs.Discv5IDVerifyX86Hash
import Proofs.P256ModPow.X86Memory

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Environment Event ScheduledExecution)
open Discv5.Hash.X86_64 (AllowedEvent LocalSchedule Prepared DigestExecution Runs Entry allEvents
  messageAt scope selector prefixEvents finalEvents writableStack digestOutput)

def narrowEnvironment {outer inner : BorrowScope} (env : Environment outer)
    (held : ∀ p, inner.protected p → outer.protected p)
    (owned : ∀ p, inner.exclusive p → outer.exclusive p) :
    Environment inner where
  memory := env.memory
  event := env.event
  keeps := fun tick cpu p h => env.keeps tick cpu p (held p h)
  permitted := fun tick cpu =>
    let allowed := env.permitted tick cpu
    ⟨fun p h => allowed.1 p (owned p h), fun p h => allowed.2.1 p (held p h),
      fun p h => allowed.2.2.1 p (held p h), fun p h => allowed.2.2.2 p (held p h)⟩

private theorem local_frame {base : Val} {inner audit : BorrowScope} {env : Environment inner}
    {s out : Cpu} {events : List Event} {tick : Nat} (path : LocalSchedule base env tick s events out)
    (access : ∀ e ∈ events, AllowedEvent audit e)
    (p : Val) (outside : ¬audit.exclusive p)
    (stable : ∀ t cpu, (env.memory t cpu).read p = cpu.mem.read p) :
    out.mem.read p = s.mem.read p := by
  induction path with
  | done => rfl
  | step _ _ _ frame _ _ ih =>
    exact (ih fun e member => access e (List.mem_cons_of_mem _ member)).trans
      ((frame p (fun hit => outside ((access _ List.mem_cons_self).2.1 p hit))).trans (stable _ _))

private theorem sha_frame {base : Val} {inner audit : BorrowScope} {env : Environment inner}
    {s out : Cpu} {events : List Event} {tick : Nat} (path : ScheduledExecution base env tick s events out)
    (access : ∀ e ∈ events, AllowedEvent audit e)
    (p : Val) (outside : ¬audit.exclusive p)
    (stable : ∀ t cpu, (env.memory t cpu).read p = cpu.mem.read p) :
    out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | cons _ _ _ frame _ _ ih =>
    exact (ih fun e member => access e (List.mem_cons_of_mem _ member)).trans
      ((frame p (fun hit => outside ((access _ List.mem_cons_self).2.1 p hit))).trans (stable _ _))

theorem scheduled_sha_frame_of_access {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s out : Cpu} {n : Nat} {events : List Event}
    {env : Environment (scope s n base sha keccak)} {tick : Nat}
    (run : Runs base sha keccak shaWord keccakWord s out n env tick events)
    (outer : BorrowScope)
    (grants : ∀ e ∈ allEvents base sha keccak s n events, AllowedEvent outer e)
    (selected : s.regs.get .rcx = 0#64)
    (p : Val) (outside : ¬outer.exclusive p)
    (stable : ∀ t cpu, (env.memory t cpu).read p = cpu.mem.read p) :
    out.mem.read p = s.mem.read p := by
  obtain ⟨prepared, entered, child, ready, _, prefixRun, digest, suffixRun⟩ := run.witness
  have prefixGrants (event) (member : event ∈ prefixEvents base sha keccak s n) :=
    grants _ (List.mem_append_left _ (List.mem_append_left _ member))
  have digestGrants (event) (member : event ∈ events) :=
    grants _ (List.mem_append_left _ (List.mem_append_right _ member))
  have suffixGrants (event) (member : event ∈ finalEvents base s) :=
    grants _ (List.mem_append_right _ member)
  have prefixFrame := local_frame prefixRun prefixGrants p outside stable
  have suffixFrame := local_frame suffixRun suffixGrants p outside stable
  have digestFrame : child.mem.read p = entered.mem.read p := by
    cases digest with
    | sha _ path => exact sha_frame path digestGrants p outside stable
    | keccak choice => exact (choice (ready.choice.trans selected)).elim
  exact suffixFrame.trans (digestFrame.trans prefixFrame)

theorem scheduled_sha_frame {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s out : Cpu} {n : Nat} {authority : Authority} {events : List Event}
    {env : Environment (scope s n base sha keccak)} {tick : Nat}
    (entry : Entry base sha keccak shaWord keccakWord s n authority)
    (run : Runs base sha keccak shaWord keccakWord s out n env tick events)
    (selected : s.regs.get .rcx = 0#64)
    (p : Val) (offFrame : ¬(writableStack s).Contains p) (offOutput : ¬(digestOutput s).Contains p)
    (stable : ∀ t cpu, (env.memory t cpu).read p = cpu.mem.read p) :
    out.mem.read p = s.mem.read p :=
  scheduled_sha_frame_of_access run _ (run.result entry).2 selected p
    (fun hit => hit.elim offFrame offOutput) stable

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
    (pc : s.rip = base + 0x6b#64) (live : s.ms = none)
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
      mem.readSize .q (logical.regs.get .rsp) = base + 0x82#64 ∧
      modeledABI logical out ∧ out.rip = base + 0x82#64 ∧ out.ms = none ∧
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
  have resume : logical.mem.readSize .q (logical.regs.get .rsp) = base + 0x82#64 :=
    read_write_word _ _ _
  exact ⟨mem, out, events, callerRun, ran, link.trans resume, modeled, modeled.1.trans resume, running, hash, bound,
    (fun p seen offStack offOutput => (frame p seen offStack offOutput).trans (kept p seen)), access⟩

end Discv5.IDVerify.X86_64
