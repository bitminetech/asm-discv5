import Proofs.Discv5DeriveKeysARM64CopyBack
import Proofs.Discv5DeriveKeysKeyData

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Imported.HKDFExtract (packedOutput)
open Crypto.HKDFSHA256 (ExpandData)

variable {s t u v : State} {layout : LinkLayout} {piece : Piece} {secret : ByteArray}

def moveReady (piece : Piece) (t : State) := (copySetup piece).prepare t

def moveEntry (layout : LinkLayout) (piece : Piece) (s t : State) :=
  (copySetup piece).child layout s (moveReady piece t)

structure Moved (layout : LinkLayout) (piece : Piece) (s t u : State) : Prop where
  stage : Staged (copySetup piece) s t (moveReady piece t)
  ready : CopyReady piece s (moveReady piece t)
  done : Copied piece s (moveEntry layout piece s t) u

theorem Moved.before (step : Moved layout piece s t u) :
    Retains (moveReady piece t).mem u.mem (workspace s) 0 piece.offset :=
  step.ready.before step.done

def shared (s t : State) := secretAt t.mem (workspace s + 24#64)

def Answer (s : State) (secret : ByteArray) :=
  (reference (inputs s)).map encode = some (material (inputs s) secret)

structure ExtractReady (s t u : State) (secret : ByteArray) : Prop where
  source : Active s t
  stage : Staged .extract s t u
  length : secret.size = 33
  answer : Answer s secret
  data : ExtractData u.mem (workspace s) (inputs s) secret

theorem Admitted.extract (initial : Admitted layout s) {events}
    (run : AtReturn layout s t events) (valid : ecdhStatus (inputs s) = 0)
    (moved : Moved layout .salt s (statusRoute t) u) :
    ExtractReady s u (Setup.extract.prepare u) (shared s t) := by
  have e := initial.resume run
  have same := (initial.accept run valid).2.2
  have answer := e.payload
  rw [if_pos valid] at answer
  have op := moved.done.active.stage initial .extract moved.done.pc
  refine ⟨moved.done.active, op, secret_size _ _, answer, ?_⟩
  have setup : Updated .salt (statusRoute t).mem
      (moveReady .salt (statusRoute t)).mem (workspace s) := moved.stage.fields
  have stage : Updated .salt t.mem
      (moveReady .salt (statusRoute t)).mem (workspace s) := by
    rw [same] at setup
    exact setup
  exact salt_to_extract e.header stage moved.before moved.done.payload.copied op.fields

structure Extracted (s t : State) (secret : ByteArray) : Prop where
  active : Active s t
  pc : t.pc = s.pc + BitVec.ofNat 64 Setup.label.offset
  length : secret.size = 33
  answer : Answer s secret
  header : Header t.mem (workspace s + 288#64) 56 32
  prkBytes : packedOutput (memoryBytes32 t.mem (workspace s + 312#64)) =
    prk (inputs s) secret

structure ExpandReady (s t u : State) (secret : ByteArray) : Prop where
  source : Active s t
  stage : Staged .expand s t u
  length : secret.size = 33
  answer : Answer s secret
  data : ∀ frame : Region, ExpandData (expandRegions (workspace s) frame)
    u.mem (keyList (inputs s) secret) (context (inputs s)) 32

theorem Extracted.expand (finished : Extracted s t secret) (initial : Admitted layout s)
    (label : Moved layout .label s t u) (ids : Moved layout .ids s u v) :
    ExpandReady s v (Setup.expand.prepare v) secret := by
  have op := ids.done.active.stage initial .expand ids.done.pc
  refine ⟨ids.done.active, op, finished.length, finished.answer, ?_⟩
  intro frame
  have first : Updated .label t.mem (moveReady .label t).mem (workspace s) := label.stage.fields
  have second : Updated .ids u.mem (moveReady .ids u).mem (workspace s) := ids.stage.fields
  have quiet : Retains t.mem (moveReady .label t).mem (workspace s) 288 344 :=
    first.retains (by decide) (by simp only [Stage.writes]; intros; omega)
  have still : Retains u.mem (moveReady .ids u).mem (workspace s) 288 394 :=
    second.retains (by decide) (by simp [Stage.writes])
  have afterLabel := still.trans (ids.before.narrow (by decide) (by decide))
  have keep : Retains (moveReady .label t).mem v.mem (workspace s) 288 368 :=
    (label.before.narrow (by decide) (by decide)).trans (afterLabel.narrow (by decide) (by decide))
  have saved := quiet.trans (keep.narrow (by decide) (by decide))
  apply expand_data frame op.fields _ _ finished.length
  · exact (saved.payload (off := 312) (by decide) (by decide)).trans (extracted_key finished.prkBytes)
  · exact context_bytes ((afterLabel.payload (off := 368) (by decide) (by decide)).trans
      label.done.payload.copied) ids.done.payload.copied
  · exact saved.header (off := 288) finished.header (by decide) (by decide)
  · exact keep.header (off := 344) first.initialized (by decide) (by decide)

end Discv5.DeriveKeys.ARM64
