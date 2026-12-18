import Proofs.Discv5DeriveKeysX86_64ExpandResume

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

variable {piece : Piece} {t : Cpu}

structure Resources (layout : LinkLayout) (s : Cpu) (a : Authority) : Prop extends Admitted layout s a where
  copy : CopyImage s a
  hash : ExpandImage (hmacBase layout s) s a
  direction : s.flags.df = false
  extractLink : canonical (Setup.extract.link s) = true
  expandLink : canonical (Setup.expand.link s) = true
  skip : canonical (s.rip + 439#64) = true

structure Transfer (layout : LinkLayout) (piece : Piece) (s t v : Cpu) (a : Authority)
    (events : List Discv5.Copy.X86_64.Observation) : Prop where
  moved : Moved layout piece s t v
  native : CopyRun piece s (moveEntry layout piece s t) v a events

theorem Resources.transfer (initial : Resources layout s a) (active : Active s t)
    (piece : Piece) (start : t.rip = s.rip + BitVec.ofNat 64 (copySetup piece).offset)
    (cursor : Cursor s t piece) :
    ∃ v events, Transfer layout piece s t v a events := by
  obtain ⟨stage, ready⟩ := active.copyReady initial.toAdmitted piece start cursor
  have site := ready.site initial.geometry layout
  obtain ⟨v, events, native⟩ := site.invoke initial.geometry initial.grants initial.copy
  exact ⟨v, events, ⟨stage, ready, ready.resume initial.geometry native⟩, native⟩

end Discv5.DeriveKeys.X86_64
