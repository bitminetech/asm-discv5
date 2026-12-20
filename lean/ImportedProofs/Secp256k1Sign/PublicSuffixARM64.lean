import ImportedProofs.Secp256k1Sign.PublicPrefixARM64

namespace Discv5.IDSign.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Hash.ARM64 (observation)
open Discv5.IDVerify.ARM64 (FetchedTrace leave statusCode exit_effect exit_observations pop_effect)

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

def statusEvents (s : State) : List InstructionObservation :=
  [instructionObservation compareKey s,
   instructionObservation (.bCond .NE 8) (runDecoded [compareKey] s)] ++
  if s.readReg64 .x0 = 4#64 then decodedEvents statusCode (test s) else []

def exitEvents (s : State) := statusEvents s ++ decodedEvents leave (translate s)

theorem status_public {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (status : s.readReg64 .x0 = t.readReg64 .x0) :
    statusEvents s = statusEvents t := by
  have cmp (u : State) : instructionObservation compareKey u =
      observation u.pc (u.pc + 4) u.sp u.sp := rfl
  have cond (u : State) :
      instructionObservation (.bCond .NE 8) (runDecoded [compareKey] u) =
      observation (u.pc + 4) (if u.readReg64 .x0 = 4#64 then u.pc + 4 + 4 else u.pc + 12) u.sp u.sp := by
    unfold instructionObservation
    change observation (u.pc + 4) (test u).pc u.sp (test u).sp = _
    rw [branch]
    split <;> rfl
  have mov (u : State) (key : u.readReg64 .x0 = 4#64) :
      decodedEvents statusCode (test u) = [observation (u.pc + 4 + 4) (u.pc + 4 + 4 + 4) u.sp u.sp] := by
    rw [branch, if_pos key]
    rfl
  unfold statusEvents
  rw [cmp,cmp,cond,cond]
  by_cases key : t.readReg64 .x0 = 4#64
  · rw [if_pos (status.trans key), if_pos key, mov s (status.trans key), mov t key, pc, sp, status]
  · have no : s.readReg64 .x0 ≠ 4#64 := fun h => key (status.symm.trans h)
    rw [if_neg no, if_neg key, if_neg no, if_neg key, pc, sp]

theorem exit_public {s t a b : State} (g : PublicGeometry s t)
    (left : Frame s (translate a)) (right : Frame t (translate b))
    (pc : a.pc = b.pc) (status : a.readReg64 .x0 = b.readReg64 .x0) :
    exitEvents a = exitEvents b := by
  have sp' := left.stack.trans ((congrArg (· - 288#64) g.stack).trans right.stack.symm)
  have sp := (status_effect a).2.2.2.1.symm.trans (sp'.trans (status_effect b).2.2.2.1)
  have pc' := (status_effect a).2.1.trans ((congrArg (· + 12#64) pc).trans (status_effect b).2.1.symm)
  have link {x y : State} (f : Frame x y) :
      y.mem.read64 (y.sp + 192#64 + 8#64) = x.readReg64 .lr := f.saved 1
  have release (u : State) : instructionObservation (address .sp .sp 192) u =
      observation u.pc (u.pc + 4) u.sp (u.sp + 192) := by
    unfold instructionObservation
    change observation u.pc (runDecoded [address .sp .sp 192] u).pc u.sp
      (runDecoded [address .sp .sp 192] u).sp = _
    rw [pop_effect]
    rfl
  unfold exitEvents
  rw [status_public pc sp status, exit_observations left.access, exit_observations right.access,
    release, release, link left, link right, pc', sp', g.link]

variable {layout : LinkLayout} {s t out : State}
    {c : Nested false .linux (signAddress s.pc layout)}

theorem status_trace
    (pc : out.pc = s.pc + 0x8c#64) (live : out.status = .Running)
    (loaded : (image layout s.pc).CodeLoaded out.mem) :
    FetchedTrace (program s.pc layout) out (statusEvents out) (translate out) := by
  obtain ⟨_,_,_,_,_,_,cmp,cond,move,_⟩ := decoded layout
  have first := single_trace cmp (by decide) pc loaded live (.localStep (by decide +kernel))
  let next := runDecoded [compareKey] out
  have addr : next.pc = s.pc + 0x90#64 := by
    change out.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have second := single_trace cond (by decide) addr loaded live (.localStep (by decide +kernel))
  have both := first.append second
  unfold translate statusEvents
  split
  next key =>
    have atMove : (test out).pc = s.pc + 0x94#64 := by
      rw [branch, if_pos key]
      change out.pc + 4#64 + 4#64 = _
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have code : (image layout s.pc).CodeLoaded (test out).mem := by
      rw [branch, if_pos key]; exact loaded
    have running : (runDecoded statusCode (test out)).status = .Running := by
      rw [branch, if_pos key]; exact live
    exact both.append (fragment_trace move atMove code running)
  next => exact both

theorem Scheduled.exit_trace {env : Peers layout s}
    {tick actual events} (run : Scheduled c env tick actual events out)
    (call : Launch layout s.pc t (inputs s) c)
    (entry : CallerEntry layout s) (hash : Hashed s t)
    (apart : (output s).Disjoint (wrapperCode s)) :
    FetchedTrace (program s.pc layout) out (exitEvents out) (doneState (translate out)) := by
  have post := run.2.1
  have code := run.resident call entry hash apart
  have status := status_trace (post.pc.trans call.dispatches.link) post.live code
  have done := run.returned call entry hash
  have tailCode : (image layout s.pc).CodeLoaded (translate out).mem := by
    rw [(status_effect out).2.2.1]; exact code
  exact status.append (fragment_trace (decoded layout).2.2.2.2.2.2.2.2.2
    (call.resumed post).pc tailCode done.live)

end Discv5.IDSign.ARM64
