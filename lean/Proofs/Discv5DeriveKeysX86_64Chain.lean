import Proofs.Discv5DeriveKeysX86_64CopyBack
import Proofs.Discv5DeriveKeysKeyData

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Imported.HKDFExtract (packedOutput)
open Crypto.HKDFSHA256 (ExpandData)

variable {s t u v : Cpu} {layout : LinkLayout} {piece : Piece} {a : Authority} {secret : ByteArray}

def moveReady (piece : Piece) (t : Cpu) := (copySetup piece).prepare t

def moveEntry (layout : LinkLayout) (piece : Piece) (s t : Cpu) :=
  (copySetup piece).child layout s (moveReady piece t)

structure Moved (layout : LinkLayout) (piece : Piece) (s t u : Cpu) : Prop where
  stage : Staged (copySetup piece) s t (moveReady piece t)
  ready : CopyReady piece s (moveReady piece t)
  done : Copied piece s (moveEntry layout piece s t) u

theorem Moved.before (step : Moved layout piece s t u) :
    Retains (byteView (moveReady piece t).mem) (byteView u.mem) (workspace s) 0 piece.offset :=
  step.ready.before step.done

def shared (s t : Cpu) := secretAt (byteView t.mem) (workspace s + 24#64)

def Answer (s : Cpu) (secret : ByteArray) :=
  (reference (inputs s)).map encode = some (material (inputs s) secret)

structure ExtractReady (s t u : Cpu) (secret : ByteArray) : Prop where
  source : Active s t
  stage : Staged .extract s t u
  length : secret.size = 33
  answer : Answer s secret
  data : ExtractData (byteView u.mem) (workspace s) (inputs s) secret

theorem Admitted.extract (initial : Admitted layout s a) {events}
    (run : AtReturn layout s t a events) (valid : ecdhStatus (inputs s) = 0)
    (moved : Moved layout .salt s (statusRoute t) u) (df : s.flags.df = false) :
    ExtractReady s u (Setup.extract.prepare u) (shared s t) := by
  have e := initial.resume run
  have same := (initial.accept run valid df).2.2
  have answer := e.payload
  rw [if_pos valid] at answer
  have op := moved.done.active.stage initial .extract moved.done.pc
  refine ⟨moved.done.active, op, secret_size _ _, answer, ?_⟩
  have setup : Updated .salt (byteView (statusRoute t).mem)
      (byteView (moveReady .salt (statusRoute t)).mem) (workspace s) := moved.stage.fields
  have stage : Updated .salt (byteView t.mem)
      (byteView (moveReady .salt (statusRoute t)).mem) (workspace s) := by
    rw [same] at setup
    exact setup
  exact salt_to_extract e.header stage moved.before moved.done.payload.copied op.fields

structure Extracted (s t : Cpu) (secret : ByteArray) : Prop where
  active : Active s t
  pc : t.rip = s.rip + BitVec.ofNat 64 Setup.label.offset
  length : secret.size = 33
  answer : Answer s secret
  header : Header (byteView t.mem) (workspace s + 288#64) 56 32
  prkBytes : packedOutput (memoryBytes32 (byteView t.mem) (workspace s + 312#64)) =
    prk (inputs s) secret

structure ExpandReady (s t u : Cpu) (secret : ByteArray) : Prop where
  source : Active s t
  stage : Staged .expand s t u
  length : secret.size = 33
  answer : Answer s secret
  data : ∀ frame : Region, ExpandData (expandRegions (workspace s) frame)
    (byteView u.mem) (keyList (inputs s) secret) (context (inputs s)) 32

theorem Extracted.expand (finished : Extracted s t secret) (initial : Admitted layout s a)
    (label : Moved layout .label s t u) (ids : Moved layout .ids s u v) :
    ExpandReady s v (Setup.expand.prepare v) secret := by
  have op := ids.done.active.stage initial .expand ids.done.pc
  refine ⟨ids.done.active, op, finished.length, finished.answer, ?_⟩
  intro frame
  have first : Updated .label (byteView t.mem) (byteView (moveReady .label t).mem) (workspace s) := label.stage.fields
  have second : Updated .ids (byteView u.mem) (byteView (moveReady .ids u).mem) (workspace s) := ids.stage.fields
  have quiet : Retains (byteView t.mem) (byteView (moveReady .label t).mem) (workspace s) 288 344 :=
    first.retains (by decide) (by simp only [Stage.writes]; intros; omega)
  have still : Retains (byteView u.mem) (byteView (moveReady .ids u).mem) (workspace s) 288 394 :=
    second.retains (by decide) (by simp [Stage.writes])
  have afterLabel := still.trans (ids.before.narrow (by decide) (by decide))
  have keep : Retains (byteView (moveReady .label t).mem) (byteView v.mem) (workspace s) 288 368 :=
    (label.before.narrow (by decide) (by decide)).trans (afterLabel.narrow (by decide) (by decide))
  have saved := quiet.trans (keep.narrow (by decide) (by decide))
  apply expand_data frame op.fields _ _ finished.length
  · exact (saved.payload (off := 312) (by decide) (by decide)).trans (extracted_key finished.prkBytes)
  · exact context_bytes ((afterLabel.payload (off := 368) (by decide) (by decide)).trans
      label.done.payload.copied) ids.done.payload.copied
  · exact saved.header (off := 288) finished.header (by decide) (by decide)
  · exact keep.header (off := 344) first.initialized (by decide) (by decide)

end Discv5.DeriveKeys.X86_64
