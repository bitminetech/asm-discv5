import ImportedProofs.Secp256k1Sign.RecordChangeLoadedARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.ARM64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop}

open Discv5.Copy.ARM64 (Observation)
open Discv5.EmitRecord.ARM64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)

variable {other : Vector UInt8 32}

open Discv5.IDVerify.ARM64 (move_effect)
open Crypto.X25519.Mul.ARM64 (mov)

variable {p : Ticket l base s x req sk key live keep buffer actual capacity used}

def Loaded (_p : Ticket l base s x req sk key live keep buffer actual capacity used) (q : State) (_ : Block) :=
  Installed s.pc q

theorem Updated.failed {snapshot tr}
    (assets : SetterAssets s x req sk live keep)
    (h : Updated s t w x sk snapshot req tr)
    (bad : full x req.writes = true) :
    Recovery.Failed s (afterSetter req.endpoint w) x req sk := by
  cases h with
  | @entry e tr run _ =>
    change Recovery.EntryFallback s x e sk live keep at assets
    exact (assets.establish run bad).1
  | @endpoint req tr kind run _ =>
    have loan : Recovery.EndpointFallback s x req sk live keep := by
      cases req <;> first | exact assets | contradiction
    rw [kind]
    exact (loan.establish run bad).1

theorem Ticket.adjusted (p : Ticket l base s x req sk key live keep buffer actual capacity used) (up : Bool)
    (h : Installed s.pc u)
    (pos : Positioned (addresses s) x req sk u (if up then .increment else .decrement)) :
    Installed s.pc (runDecoded (adjust (Discv5.RecordChange.ARM64.op up)) u) := by
  have ptr : u.readReg64 .x20 = rootPtr s := by
    cases up <;> exact pos.inputs
  have rights : u.mem.canRead (u.readReg64 .x20 + 104) 8 = true ∧
      u.mem.canWrite (u.readReg64 .x20 + 104) 8 = true := by cases up <;> exact pos.access
  have off : ∀ q, keep q → ∀ j : Fin 8, q ≠ u.readReg64 .x20 + 104 + BitVec.ofNat 64 j.val := by
    rw [ptr];exact p.fallback.off
  refine h.retained ?_ (adjust_retains up u rights.1 rights.2 off)
    (fun j hj => p.fallback.retained _ (p.provision.text j hj))
  rw [(adjust_effect up rights.1 rights.2).2.2.2.1]
  simp only [Memory.write64,perm_write8]
  exact fun _ => trivial

theorem Ticket.sign_loaded (p : Ticket l base s x req sk key live keep buffer actual capacity used)
    (h : Installed s.pc u) (back : Installed s.pc v)
    (pos : ∀ b ∈ signingBlocks, Positioned (addresses s) x req sk (signs u v b) b) :
    ∀ b ∈ signingBlocks, Loaded p (signs u v b) b := by
  have counted := p.adjusted true h (pos .increment (by simp [signingBlocks]))
  intro b hb
  simp [signingBlocks] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact h
  · exact counted
  · apply counted.same
    change (runDecoded [mov .x0 .x20] _).mem = _
    rw [show Reg.x0 = Reg.gpr 0 from rfl,show Reg.x20 = Reg.gpr 20 from rfl,move_effect];rfl
  · exact back

theorem Ticket.checked_loaded (_p : Ticket l base s x req sk key live keep buffer actual capacity used)
    (h : Installed s.pc v) (pos : Positioned (addresses s) x req sk v .status) : Installed s.pc (checked v) := by
  apply h.same
  rw [checked,status_effect v true s.pc pos.pc];rfl

theorem Ticket.restore_loaded (p : Ticket l base s x req sk key live keep buffer actual capacity used) {tr}
    (text : covers p.provision.backup s.pc bytes.length)
    (h : Installed s.pc u) (bad : Recovery.Failed s u x req sk)
    (grant : Recovery.Grant s.pc u) (run : Recovery.Restored s.pc u v tr) :
    (∀ b ∈ rollbackBlocks, Loaded p (rollbackState u b) b) ∧ Installed s.pc v := by
  constructor
  · intro b hb
    simp [rollbackBlocks] at hb
    rcases hb with rfl | rfl
    · exact h
    · exact h.same (restore_args u).2.2.2.1
  · have kept := (Recovery.Restored.retains bad grant run p.provision.fullLoan.off).2
    refine h.retained ?_ kept text
    have ready := Recovery.ready grant
    have rights := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ (ready.entry grant) run.1.1).2.2
    rw [ready.memory] at rights
    exact rights

end Discv5.RecordChange.ARM64
