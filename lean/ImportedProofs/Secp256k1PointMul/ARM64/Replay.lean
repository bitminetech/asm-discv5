import ImportedProofs.Secp256k1PointMul.ARM64.Code
import ImportedProofs.Secp256k1PointAdd.ARM64.FPCR
import ImportedProofs.Secp256k1PointDouble.ARM64.FPCR

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine fragment_replay checkStraightLine_permitted)

abbrev Word := BitVec 64
abbrev Addition := Secp256k1PointAdd.ARM64.Image
abbrev Doubling := Secp256k1PointDouble.ARM64.Image

inductive Image where
  | wrapper
  | add (image : Addition)
  | double (image : Doubling)

def addBase (base : Word) : Word := base + BitVec.ofNat 64 addOffset
def doubleBase (base : Word) : Word := base + BitVec.ofNat 64 doubleOffset

def images (base : Word) : Image → Arm64.Program
  | .wrapper => program base
  | .add i => Secp256k1PointAdd.ARM64.images (addBase base) i
  | .double i => Secp256k1PointDouble.ARM64.images (doubleBase base) i

def ImagesLoaded (base : Word) (memory : Arm64.Memory) : Prop :=
  ∀ image, (images base image).CodeLoaded memory

private theorem embed {I : Type} {child : I → Arm64.Program} {base : Word}
    (tag : I → Image) (bound : ∀ i, images base (tag i) = child i)
    {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution child s events t) : LinkedExecution (images base) s events t := by
  induction run with
  | nil s running => exact .nil s running
  | @step _ _ _ image _ operation live fixed fetched _ continuing =>
    exact .step (routine := tag image) operation live (by rwa [bound]) (by rwa [bound]) continuing

theorem embed_add {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Secp256k1PointAdd.ARM64.images (addBase base)) s events t) :
    LinkedExecution (images base) s events t :=
  embed .add (fun _ => rfl) run

theorem embed_double {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Secp256k1PointDouble.ARM64.images (doubleBase base)) s events t) :
    LinkedExecution (images base) s events t :=
  embed .double (fun _ => rfl) run

theorem loaded_after {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (images base) s events t) (loaded : ImagesLoaded base s.mem) :
    ImagesLoaded base t.mem := fun i => run.keeps_code (loaded i)

theorem wrapper_fetch {base : Word} {s : Arm64.State} {offset : Nat} {op : Arm64.Instr}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (decoded : decodeAt program offset = some op) :
    (images base .wrapper).fetch s.pc = some op := by
  have rel : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rwa [rel]

set_option maxHeartbeats 3000000 in
theorem wrapper_step {base : Word} {s : Arm64.State} {offset : Nat} {op : Arm64.Instr}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (decoded : decodeAt program offset = some op) (allowed : Operation op)
    (loaded : ImagesLoaded base s.mem) (live : s.status = .Running)
    (nextLive : (execute op s).status = .Running) :
    LinkedExecution (images base) s [instructionObservation op s] (execute op s) := by
  have site := wrapper_fetch pc fits decoded
  exact .step (routine := .wrapper) allowed live site (loaded_fetch_of_fetch (loaded .wrapper) site)
    (.nil _ nextLive)

theorem wrapper_fragment {base : Word} {s : Arm64.State} {offset : Nat} {ops : List Arm64.Instr}
    (checked : checkStraightLine program offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (loaded : ImagesLoaded base s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (images base) s (Crypto.HMACSHA256.ARM64.decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, run⟩ := fragment_replay checked pc (loaded .wrapper) live
  rw [← run.decoded_events]
  exact replay_linked (imageAt := images base) (routine := .wrapper) run (checkStraightLine_permitted checked)

end Discv5.Imported.Secp256k1PointMul.ARM64
