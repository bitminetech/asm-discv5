import Proofs.Discv5DeriveKeysARM64ExpandResume

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

variable {piece : Piece} {t : State}

structure Resources (layout : LinkLayout) (s : State) : Prop extends Admitted layout s where
  copy : CopyImage s
  hash : ExpandImage (hmacBase layout s) s

structure Transfer (layout : LinkLayout) (piece : Piece) (s t v : State)
    (events : List Discv5.Copy.ARM64.Observation) : Prop where
  moved : Moved layout piece s t v
  native : CopyRun piece s (moveEntry layout piece s t) v events

theorem Resources.transfer (initial : Resources layout s) (active : Active s t)
    (piece : Piece) (start : t.pc = s.pc + BitVec.ofNat 64 (copySetup piece).offset)
    (cursor : Cursor s t piece) :
    ∃ v events, Transfer layout piece s t v events := by
  obtain ⟨stage, ready⟩ := active.copyReady initial.toAdmitted piece start cursor
  have site := ready.site initial.geometry layout
  obtain ⟨v, events, native⟩ := site.invoke initial.geometry initial.grants initial.copy
  exact ⟨v, events, ⟨stage, ready, ready.resume initial.geometry native⟩, native⟩

end Discv5.DeriveKeys.ARM64
