import ImportedProofs.Discv5OnHandshake.ARM64Handler

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

open private Discv5.DeriveKeys.ARM64.path_unique from Proofs.Discv5DeriveKeysARM64AllRuns

theorem decode_segment {s t q ys} (x : ENRDecode.ARM64.Invocation (deployment l initial.pc c.record))
      (call : AtChild initial.pc l q .decode s)
      (work : q.work = l.scratch.base)
      (off : x.off = 24) (wire : x.wire = i.record)
      (entryState : x.cpu = s)
      (path : x.Scheduled (Discv5.Hash.ARM64.stationary (deployment l initial.pc c.record).scope) 0 ys t)
      (safe : let z := deployment l initial.pc c.record
        ENRDecode.ARM64.ScheduledResult z.base z.target z.scratch z.out i.record
          (Discv5.Hash.ARM64.stationary z.scope) 0 s ys t) :
    Segment c i [.child .decode] s t := by
  refine Block.single (.decode x entryState path) (.decode x call work off wire entryState path safe) ?_
  intro e v other
  cases other with
  | decode y start alt =>
    unfold ENRDecode.ARM64.Invocation.Scheduled at path alt
    rw [start,← entryState] at alt
    obtain ⟨rfl,rfl⟩ := Discv5.DeriveKeys.ARM64.path_unique alt.1 path.1 alt.2.1 path.2.1 alt.2.2 path.2.2
    exact ⟨rfl,rfl⟩

theorem verify_segment {s t q j src ys} (x : IDVerify.ARM64.Invocation c.signature)
      (call : AtChild initial.pc l q .verify s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
      (reached : Reached i j src)
      (args : IDVerify.ARM64.SignatureArgs l j src x.cpu)
      (input : IDVerify.ARM64.inputs x.cpu = identity i j src)
      (entryState : x.cpu = s)
      (path : x.Scheduled (Discv5.Hash.ARM64.stationary (IDVerify.ARM64.callScope c.signature x.cpu)) 0 ys t)
      (limit : ys.length ≤ IDVerify.ARM64.instructionBudget)
      (safe : ∀ e ∈ ys, CallAccess (IDVerify.ARM64.callScope c.signature s) (observedAccessEvent e)) :
    Segment c i [.child .verify] s t := by
  refine Block.single (.verify x entryState path) (.verify x call work state slot peer reached args input entryState path limit safe) ?_
  intro e v other
  cases other with
  | verify y start alt =>
    unfold IDVerify.ARM64.Invocation.Scheduled at path alt
    rw [start,← entryState] at alt
    obtain ⟨rfl,rfl⟩ := Discv5.DeriveKeys.ARM64.path_unique alt.1 path.1 alt.2.1 path.2.1 alt.2.2 path.2.2
    exact ⟨rfl,rfl⟩

theorem derive_segment {s t ys q j src}
      (call : AtChild initial.pc l q .derive s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base)
      (signed : Authenticator i j src)
      (path : DeriveKeys.ARM64.Derived c.derive initial.pc l q i j s t ys) :
    Segment c i [.child .derive] s t := by
  refine Block.single (.derive path.native.path path.native.pc path.native.first) (.derive call work state slot signed path) ?_
  intro e v other
  cases other with
  | derive alt ret first =>
    obtain ⟨rfl,rfl⟩ := Discv5.DeriveKeys.ARM64.path_unique alt path.native.path ret path.native.pc first path.native.first
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.ARM64
