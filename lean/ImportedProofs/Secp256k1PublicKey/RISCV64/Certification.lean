import ImportedProofs.Secp256k1PublicKey.RISCV64.UserPeers
import Proofs.P256ModPow.RISCVCopyAccess

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (DecodedBytes CodeLoaded byteLength decodeSequence instructionAt decodedBytes)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)

structure TextAdmission (base : Addr) (s : CPU) : Prop where
  loaded : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base instructions
  readOnly : ∀ i < byteLength instructions, (s.mem.perm (base + BitVec.ofNat 64 i)).w = false
  aligned : base.toNat % 2 = 0
  executable : s.mem.canExec base (byteLength instructions + 2) = true

theorem op_permissions (op : Op) (s : CPU) (p : Addr) :
    (op.step s).mem.perm p = s.mem.perm p := by
  cases op with
  | core op => exact op.permissions s p
  | orImmediate => rfl

theorem TextAdmission.executableAt {base : Addr} {s : CPU} (h : TextAdmission base s)
    {off width : Nat} (pc : s.pc = base + BitVec.ofNat 64 off) (even : off % 2 = 0)
    (fits : off + width ≤ byteLength instructions + 2) :
    s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc width = true := by
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · have aligned := h.aligned
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp h.executable _ (by omega)

private theorem protects_cell (op : Op) (s : CPU) (p : Addr)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (readOnly : (s.mem.perm p).w = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op => exact op.protected_cell s p allowed (by simp only [readOnly, Bool.false_and])
  | orImmediate => rfl

theorem TextAdmission.next {base : Addr} {s : CPU} (h : TextAdmission base s) (op : Op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) : TextAdmission base (op.step s) := by
  refine ⟨?_, ?_, h.aligned, ?_⟩
  · intro i hi
    have protect := protects_cell op s _ allowed (h.readOnly i hi)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ protect)).trans (h.loaded i hi)
  · intro i hi
    rw [op_permissions]
    exact h.readOnly i hi
  · exact (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op_permissions op s) (·.x) base
      (byteLength instructions + 2)).trans h.executable

theorem executeWrapper_append (a b : List Op) (s : CPU) :
    executeWrapper (a ++ b) s = executeWrapper b (executeWrapper a s) := List.foldl_append

theorem TextAdmission.after {base : Addr} {s : CPU} {ops : List Op}
    (h : TextAdmission base s) (run : WrapperCertified base s ops) :
    TextAdmission base (executeWrapper ops s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op tail ih => exact ih (h.next op run.1.allowed) run.2

theorem WrapperCertified.append {base : Addr} {s : CPU} {a b : List Op}
    (left : WrapperCertified base s a) (right : WrapperCertified base (executeWrapper a s) b) :
    WrapperCertified base s (a ++ b) := by
  induction a generalizing s with
  | nil => exact right
  | cons op tail ih => exact ⟨left.1, ih left.2 right⟩

theorem decodeAt_site {off : Nat} {op : Op} (found : decodeAt off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width instructions 0 off op) := by
  unfold decodeAt instructionAt at found
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, picked, value⟩ := Option.bind_eq_some_iff.mp lookup
  have pair : entry = (off, op) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj value)
  have listed := List.mem_of_find?_eq_some picked
  rw [pair] at listed
  exact decodedBytes scanned listed

theorem op_fetch_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | core op => exact Crypto.RISCV64.Linked.fetch_head op s
  | orImmediate => rfl

theorem certified_site {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (text : TextAdmission base s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (exactCode : decodeAt off = some op) (even : off % 2 = 0)
    (inside : off + 4 ≤ byteLength instructions + 2) (width : op.width ≤ 4)
    (data : ((op.accesses s).drop 1).all (Access.permitted s.mem) = true) :
    CertifiedSite base s op := by
  have fetch := text.executableAt pc even inside
  have active := (text.executableAt pc even (by omega : off + op.width ≤ byteLength instructions + 2)).2
  refine ⟨⟨off, decodeAt_site exactCode, pc⟩, text.loaded, fetch.1, fetch.2, ?_⟩
  rw [op_fetch_head op s]
  simp only [List.all_cons, Bool.and_eq_true]
  exact ⟨by simp [Access.permitted, fetch.1, active], data⟩

def FragmentSafe (base : Addr) : CPU → List (Nat × Op) → Prop
  | _, [] => True
  | s, (off, op) :: tail =>
    (s.pc = base + BitVec.ofNat 64 off) ∧
    ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
    FragmentSafe base (op.step s) tail

def fragmentDecoded (sites : List (Nat × Op)) : Bool :=
  sites.all fun p => decide (decodeAt p.1 = some p.2 ∧ p.1 % 2 = 0 ∧
    p.1 + 4 ≤ byteLength instructions + 2 ∧ p.2.width ≤ 4)

theorem fragment_certified {base : Addr} {s : CPU} {sites : List (Nat × Op)}
    (text : TextAdmission base s) (code : fragmentDecoded sites = true) (safe : FragmentSafe base s sites) :
    WrapperCertified base s (sites.map Prod.snd) := by
  induction sites generalizing s with
  | nil => trivial
  | cons site tail ih =>
    have checks := Bool.and_eq_true_iff.mp code
    obtain ⟨exactCode, even, inside, width⟩ := of_decide_eq_true checks.1
    have site := certified_site text safe.1 exactCode even inside width safe.2.1
    exact ⟨site, ih (text.next _ site.allowed) checks.2 safe.2.2⟩

def annotate (off : Nat) : List Op → List (Nat × Op)
  | [] => []
  | op :: tail => (off, op) :: annotate (off + op.width) tail

@[simp] theorem annotate_ops (off : Nat) (ops : List Op) : (annotate off ops).map Prod.snd = ops := by
  induction ops generalizing off with
  | nil => rfl
  | cons op tail ih => simp [annotate, ih]

private def Op.linear : Op → Bool
  | .core op => op.linear
  | .orImmediate .. => true

private theorem linear_pc (op : Op) (straight : op.linear = true) (s : CPU) :
    (op.step s).pc = s.pc + BitVec.ofNat 64 op.width := by
  cases op with
  | core op => exact op.linear_pc straight s
  | orImmediate => rfl

def linearFragment : List Op → Bool
  | [] => true
  | op :: tail => (tail.isEmpty || op.linear) && linearFragment tail

def DataAdmitted : CPU → List Op → Prop
  | _, [] => True
  | s, op :: tail => ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧ DataAdmitted (op.step s) tail

private theorem linear_fragment_safe {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (pc : s.pc = base + BitVec.ofNat 64 off) (linear : linearFragment ops = true) (data : DataAdmitted s ops) :
    FragmentSafe base s (annotate off ops) := by
  induction ops generalizing s off with
  | nil => trivial
  | cons op tail ih =>
    refine ⟨pc, data.1, ?_⟩
    cases tail with
    | nil => trivial
    | cons next rest =>
      have checks := Bool.and_eq_true_iff.mp linear
      apply ih _ checks.2 data.2
      have straight : op.linear = true := by simpa using checks.1
      rw [linear_pc op straight, pc, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem linear_fragment_certified {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (text : TextAdmission base s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (decoded : fragmentDecoded (annotate off ops) = true) (linear : linearFragment ops = true) (data : DataAdmitted s ops) :
    WrapperCertified base s ops := by
  simpa only [annotate_ops] using fragment_certified text decoded (linear_fragment_safe pc linear data)

def dataTrace : List Op → CPU → List (List Access)
  | [], _ => []
  | op :: tail, s => (op.accesses s).drop 1 :: dataTrace tail (op.step s)

theorem allowed_after_step (op : Op) (s : CPU) (access : Access)
    (allowed : access.permitted s.mem = true) : access.permitted (op.step s).mem = true := by
  cases op with
  | core op => exact Crypto.P256.ModPow.RISCV64.allowed_after op s access allowed
  | orImmediate => exact allowed

theorem dataTrace_append (a b : List Op) (s : CPU) :
    dataTrace (a ++ b) s = dataTrace a s ++ dataTrace b (executeWrapper a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons head tail ih =>
    change _ :: dataTrace (tail ++ b) (head.step s) =
      _ :: (dataTrace tail (head.step s) ++ dataTrace b (executeWrapper tail (head.step s)))
    rw [ih]

theorem data_admitted_of_trace {s : CPU} {ops : List Op}
    (allowed : ∀ grp ∈ dataTrace ops s, ∀ access ∈ grp, access.permitted s.mem = true) :
    DataAdmitted s ops := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    refine ⟨List.all_eq_true.mpr (allowed _ List.mem_cons_self), ih ?_⟩
    intro grp seen access hit
    exact allowed_after_step op s access (allowed _ (List.mem_cons_of_mem _ seen) access hit)

theorem linear_trace_agreement {s t : CPU} {ops : List Op}
    (pc : s.pc = t.pc) (linear : linearFragment ops = true)
    (data : dataTrace ops s = dataTrace ops t) : wrapperTrace ops s = wrapperTrace ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op tail ih =>
    have h := List.cons.inj data
    have addresses : op.accesses s = op.accesses t := by
      rw [op_fetch_head op s, op_fetch_head op t, pc, h.1]
    have head : (s.pc, op.accesses s) = (t.pc, op.accesses t) := Prod.ext pc addresses
    change (s.pc, op.accesses s) :: wrapperTrace tail (op.step s) =
      (t.pc, op.accesses t) :: wrapperTrace tail (op.step t)
    apply congrArg₂ List.cons head
    cases tail with
    | nil => rfl
    | cons next tail =>
      have checked := Bool.and_eq_true_iff.mp linear
      have straight : op.linear = true := by simpa using checked.1
      exact ih (by rw [linear_pc op straight, linear_pc op straight, pc]) checked.2 h.2

end Discv5.Imported.Secp256k1PublicKey.RISCV64
