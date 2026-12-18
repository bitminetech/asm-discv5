import Proofs.Discv5DeriveKeysRISCV64ExpandSerial

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

variable {piece : Piece} {t : CPU}

/-- Linux translation and ordinary RAM at a machine boundary. The virtual
    register values and contents of private stack bytes are unrestricted. -/
structure CopyPlatform (s : CPU) (memory : TranslatedMemory) (place : Placement) : Prop where
  mapping : ∀ piece, CopyMapping memory place piece s
  represent : ∀ piece (u : CPU),
    (∀ p, ¬ (stack s).Contains p → u.mem.cells p = s.mem.cells p) →
    AccessFrame s.mem u.mem →
    ∃ m, VirtualState memory m u ∧
      LinuxBoundary place m (codeRegion (copyBase s)) (nativeSource piece s) (nativeDest piece s)

structure Resources (layout : LinkLayout) (s : CPU) : Prop extends Admitted layout s where
  copy : CopyImage s
  hash : ExpandImage (hmacBase layout s) s
  platform : ∃ memory place, CopyPlatform s memory place
  extractLink : (Setup.extract.link s).toNat % 2 = 0
  expandLink : (Setup.expand.link s).toNat % 2 = 0

structure Transfer (layout : LinkLayout) (piece : Piece) (s t v : CPU)
    (events : List Discv5.Copy.RISCV64.Access) : Prop where
  moved : Moved layout piece s t v
  native : ∃ memory place m out, CopyPlatform s memory place ∧
    VirtualState memory m (moveEntry layout piece s t) ∧
    CopyRun piece s (moveEntry layout piece s t) v memory place m out events

theorem Resources.transfer (initial : Resources layout s) (active : Active s t)
    (piece : Piece) (start : t.pc = s.pc + BitVec.ofNat 64 (copySetup piece).offset)
    (cursor : Cursor s t piece) :
    ∃ v events, Transfer layout piece s t v events := by
  obtain ⟨stage, ready⟩ := active.copyReady initial.toAdmitted piece start cursor
  have site := ready.site initial.geometry layout
  obtain ⟨memory, place, hardware⟩ := initial.platform
  obtain ⟨m, view, ram⟩ := hardware.represent piece _ site.outside site.forward
  obtain ⟨v, out, events, native⟩ := site.invoke initial.geometry initial.copy view
    (hardware.mapping piece) ram
  exact ⟨v, events, ⟨stage, ready, ready.resume initial.geometry native⟩,
    memory, place, m, out, hardware, view, native⟩

end Discv5.DeriveKeys.RISCV64
