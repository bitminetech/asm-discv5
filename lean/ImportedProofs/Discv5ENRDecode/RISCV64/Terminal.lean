import ImportedProofs.Discv5ENRDecode.RISCV64.Trace

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record)
open EthLib.Networking.Enr (Enr)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)
variable {s t u v a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat} {record : Enr} {key : ByteArray}
  {groups : List (List Access)} {d : Decision} {n : Nat}

open AES128GHASH.RV64 (octets)
open Discv5.Imported.Secp256k1Decompress.RISCV64 (stepBound)
open Discv5.Imported.Secp256k1Verify.RISCV64 (acceptedBound)

structure Lane (linked : LinkedImage) (input : ByteList) (size : Nat) where
  layout : TranslatedMemory
  ram : Addr → Prop
  start : RegisterMachine
  s : CPU
  env : Nat → Option (PeerWrite layout ram)
  guard : GuardAccess linked s
  buffers : Buffers s input size
  platform : DecoderPlatform layout ram start s

structure AuthHost (x : Lane linked input size) where
  placement : CopyLayout
  hashPlacement : Discv5.Copy.RISCV64.Placement
  headerPlacement : Discv5.StoreBE.RISCV64.Placement
  scan : ScanHost x.layout x.ram linked x.start x.s input size placement
  point : Point.Host x.layout linked x.s size
  moves : ScratchMoves x.layout x.ram linked x.start x.s input placement
  header : HeaderCall.Mapping x.layout x.ram headerPlacement linked x.start x.s
  image : HashCall.Image linked x.s
  hashText : ∀ i < 102, x.layout.observed (hashAddress linked + BitVec.ofNat 64 i)
  node : HashCall.Mapping x.layout x.ram hashPlacement linked x.start x.s .nodeID 64
  digest : ∀ len, len ≤ 238 →
    HashCall.Mapping x.layout x.ram hashPlacement linked x.start x.s .signedContent len
  verifier : Verifier.Host x.layout linked x.s size

abbrev Lane.Here (x : Lane linked input size) := Live x.layout x.ram x.start x.s
abbrev Lane.Path (x : Lane linked input size) := Chain x.layout x.ram linked x.env

structure Finished (x : Lane linked input size) (out : RegisterMachine) (v : CPU) : Prop where
  live : x.Here out v
  pc : v.pc = x.s.reg 1
  stack : v.reg 2 = x.s.reg 2
  kept : ∀ r ∈ saveRegisters, v.reg r = x.s.reg r
  code : v.reg 10 = outcomeStatus (reference size input.bytes)
  frame : Frozen x.s v
  short : reference size input.bytes = .bufferTooSmall →
    ∀ addr, ¬(stackBuffer x.s).Contains addr → v.mem.cells addr = x.s.mem.cells addr
  publish : ∀ checked, reference size input.bytes = .checked checked →
    checked.publish = .ok (octets v.mem (x.s.reg 12) 3208)

def Trace.withoutHash : Trace → Bool
  | .hash .. => false
  | .join x y => x.withoutHash && y.withoutHash
  | _ => true

/-- A construction witness for the decoder proof. Erasing the extra
hash entry data gives the unchanged scheduled machine semantics. -/
inductive Witness (x : Lane linked input size) :
    Nat → RegisterMachine → Trace → RegisterMachine → Prop
  | plain {i m tr out} (run : x.Path i m tr out) (noHash : tr.withoutHash = true) :
      Witness x i m tr out
  | hash {i m u es out}
      (run : HashCall.Checked (HashCall.binding linked) u x.env i m es out)
      (scope : ∀ a ∈ es, a.Within x.layout.observed) :
      Witness x i m (.hash (HashCall.cost (HashCall.binding linked) u) es) out
  | join {i m mid out tr more}
      (head : Witness x i m tr mid) (tail : Witness x (i + tr.steps) mid more out) :
      Witness x i m (.join tr more) out

theorem Witness.erase {x : Lane linked input size} {i tr}
    (h : Witness x i m tr out) : x.Path i m tr out := by
  induction h with
  | plain p => exact p
  | hash run scope => exact .hash run.path scope
  | join _ _ p q => exact .join p q

theorem Witness.single {x : Lane linked input size} {i n es}
    (h : NativeLocal x.layout x.ram linked m (peerWindow x.env i n) es out) :
    Witness x i m (localTrace n es) out := .plain (.single h) rfl

theorem Witness.digest {x : Lane linked input size} {i which es}
    (h : HashCall.At linked x.s which n u)
    (run : HashCall.Checked (HashCall.binding linked) u x.env i m es out)
    (scope : ∀ a ∈ es, a.Within x.layout.observed) :
    Witness x i m (.hash (HashCall.time linked n) es) out := by
  rw [← h.duration]
  exact .hash run scope

def Lane.Finish (x : Lane linked input size) (i : Nat) (m : RegisterMachine) (tr : Trace) :=
  ∃ out v, Witness x i m tr out ∧ Finished x out v

def Both (x y : Lane linked input size) (i j : Nat) (m l : RegisterMachine) (bound : Nat) : Prop :=
  ∃ tr, tr.steps ≤ bound ∧ x.Finish i m tr ∧ y.Finish j l tr

variable {x y : Lane linked input size} {i j k b : Nat} {l r : RegisterMachine} {tr tr' : Trace}

theorem Lane.Finish.prepend (head : Witness x i m tr mid)
    (tail : x.Finish (i + tr.steps) mid tr') : x.Finish i m (.join tr tr') := by
  obtain ⟨o, z, p, f⟩ := tail
  exact ⟨o, z, .join head p, f⟩

theorem Both.attach (left : Witness x i m tr mid) (right : Witness y j l tr' r)
    (same : tr = tr') (cost : tr.steps + k ≤ b)
    (tail : Both x y (i + tr.steps) (j + tr'.steps) mid r k) : Both x y i j m l b := by
  subst tr'
  obtain ⟨t, budget, a, c⟩ := tail
  exact ⟨.join tr t, Nat.le_trans (Nat.add_le_add_left budget _) cost,
    a.prepend left, c.prepend right⟩

theorem Both.prepend (left : x.Path i m tr mid) (right : y.Path j l tr' r)
    (same : tr = tr') (cost : tr.steps + k ≤ b)
    (tail : Both x y (i + tr.steps) (j + tr'.steps) mid r k)
    (plain : tr.withoutHash = true := by rfl) : Both x y i j m l b :=
  Both.attach (.plain left plain) (.plain right (same ▸ plain)) same cost tail

theorem Lane.invalid (x : Lane linked input size) (i : Nat) (here : x.Here m u)
    (image : Resident linked u) (pc : u.pc = linkedAddress linked + 1004#64)
    (frame : ExitFrame x.s u) (keep : Frozen x.s u)
    (bad : reference size input.bytes = .invalidRecord) :
    x.Finish i m (localTrace 16 (invalidEvents linked u)) := by
  obtain ⟨run, abi, status, mem⟩ := invalid_return image pc frame x.guard.aligned
  obtain ⟨o, path, live⟩ := run.scheduled x.platform here (peerWindow_length x.env i 16)
  refine ⟨o, _, .single path, live, abi.pc, abi.stack, abi.restored, ?_, keep.same mem, ?_, ?_⟩
  · rw [bad]; exact status
  · simp [bad]
  · simp [bad]

theorem Lane.accept (x : Lane linked input size) (i : Nat) (here : x.Here m u)
    (image : Resident linked u) (pc : u.pc = linkedAddress linked + 1006#64)
    (frame : ExitFrame x.s u) (keep : Frozen x.s u) (code : u.reg 10 = 0)
    {checked : CheckedRecord} (yes : reference size input.bytes = .checked checked)
    (published : checked.publish = .ok (octets u.mem (x.s.reg 12) 3208)) :
    x.Finish i m (localTrace 15 (returnEvents linked u)) := by
  have abi := return_shape linked frame x.guard.aligned
  obtain ⟨o, path, live⟩ := (return_run image pc frame).scheduled x.platform here (peerWindow_length x.env i 15)
  refine ⟨o, _, .single path, live, abi.pc, abi.stack, abi.restored, ?_, keep.same abi.memory, ?_, ?_⟩
  · rw [yes]; exact abi.status.trans code
  · simp [yes]
  · intro other eq
    cases Outcome.checked.inj (eq.symm.trans yes)
    rwa [abi.memory]

end Discv5.ENRDecode.RISCV64
