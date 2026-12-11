import ImportedProofs.Discv5ReseedX86_64.Schedule

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
set_option maxHeartbeats 1400000

theorem fetched_in_wrapper {base branch s i} (fetched : fetch base branch s = some i)
    (valid : (wrapperRegion base).Valid) (p : Val)
    (inside : DataByte ⟨false,s.rip,i.len⟩ p) : (wrapperRegion base).Contains p := by
  unfold fetch at fetched
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp fetched
  obtain ⟨j, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, bound, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
  obtain rfl := Option.some.inj eq
  have extentBound : (s.rip-base).toNat + j.len ≤ extent := by
    by_contra no
    simp only [guard, no, if_false] at bound
    cases bound
  obtain ⟨displacement, idx, eq⟩ := inside
  let initial := (s.rip-base).toNat
  have address : s.rip = base + BitVec.ofNat 64 initial := by
    change s.rip = base + BitVec.ofNat 64 (s.rip-base).toNat
    exact (Crypto.ARM64.Imported.address_reconstruct base s.rip).symm
  rw [eq, address, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ valid
  change displacement < j.len at idx
  change initial + displacement < extent
  omega

def dataOwned (scope : BorrowScope) (accesses : List DataAccess) : Prop :=
  (∀ p, ObservedByte accesses false p → scope.protected p) ∧
    (∀ p, ObservedByte accesses true p → scope.exclusive p)

theorem wrapper_callAccess {base target branch s orig i} (authority : Authority)
    (entry : Entry base target branch orig authority) (fetched : fetch base branch s = some i)
    (bounds : dataOwned (scope base target orig) accesses) :
    CallAccess (scope base target orig) (ReportedAccess s.rip i accesses) := by
  refine ⟨?_, bounds.2, fun _ => id, fun _ => id⟩
  intro p read
  rcases read with code | operand
  · exact Or.inl (Or.inl (fetched_in_wrapper fetched entry.wrapperValid p code))
  · exact bounds.1 p operand

theorem dataOwned_nil (scope : BorrowScope) : dataOwned scope [] := by
  constructor <;> rintro p ⟨a,mem,_⟩ <;> cases mem

theorem dataOwned_write {scope : BorrowScope} {address : Val} {n : Nat}
    (owned : ∀ p, DataByte ⟨true,address,n⟩ p → scope.exclusive p) :
    dataOwned scope [⟨true,address,n⟩] := by
  constructor
  · rintro p ⟨a,mem,read,_⟩
    have : a = ⟨true,address,n⟩ := by simpa using mem
    subst a
    cases read
  · rintro p ⟨a,mem,_,whereAt⟩
    have : a = ⟨true,address,n⟩ := by simpa using mem
    subst a
    exact owned p whereAt

theorem dataOwned_read {scope : BorrowScope} {address : Val} {n : Nat}
    (owned : ∀ p, DataByte ⟨false,address,n⟩ p → scope.protected p) :
    dataOwned scope [⟨false,address,n⟩] := by
  constructor
  · rintro p ⟨a,mem,_,whereAt⟩
    have : a = ⟨false,address,n⟩ := by simpa using mem
    subst a
    exact owned p whereAt
  · rintro p ⟨a,mem,write,_⟩
    have : a = ⟨false,address,n⟩ := by simpa using mem
    subst a
    cases write

theorem access_subregion (outer : Region) (valid : outer.Valid)
    (write : Bool) (off n : Nat) (bound : off + n ≤ outer.bytes) (p : Val)
    (inside : DataByte ⟨write,outer.base + BitVec.ofNat 64 off,n⟩ p) : outer.Contains p := by
  obtain ⟨j, hj, loc⟩ := inside
  change j < n at hj
  change p = outer.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j at loc
  rw [loc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

inductive ArgCase where
  | active
  | captured
  | inputStaged
  | full
  deriving DecidableEq

def ArgCase.Rel (phase : ArgCase) (orig s : Cpu) : Prop :=
  (phase ≠ .active → s.regs.get .rbx = orig.regs.get .rdi) ∧
  ((phase = .active ∨ phase = .captured) → s.regs.get .rdi = orig.regs.get .rdi) ∧
  (phase ≠ .full → s.regs.get .rsi = orig.regs.get .rsi)

def PrepareOp.nextArgs (phase : ArgCase) : PrepareOp → ArgCase
  | .move .rbx .rdi => .captured
  | .move .rdi .rsp => .inputStaged
  | .lea => .full
  | _ => phase

def PrepareOp.argsOk (phase : ArgCase) : PrepareOp → Bool
  | .move .rbx .rdi => phase == .active
  | .move .rdi .rsp => phase == .captured
  | .move _ _ => false
  | .lea => phase == .inputStaged
  | .load .rbx offset _ => phase == .captured && decide (112 ≤ offset ∧ offset + 8 ≤ 144)
  | .load .rsi offset _ => phase == .captured && decide (offset + 8 ≤ 32)
  | .load _ _ _ => false
  | _ => true

def prefixArgs (phase : ArgCase) : List PrepareOp → Bool
  | [] => true
  | op::rest => op.argsOk phase && prefixArgs (op.nextArgs phase) rest

theorem prefix_args_ok : prefixArgs .active prefixOps = true := by decide

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
set_option maxHeartbeats 1800000

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem PrepareOp.arg_transition (op : PrepareOp) (phase : ArgCase) (orig s : Cpu) (live : s.ms = none)
    (roles : phase.Rel orig s) (ok : op.argsOk phase = true) :
    (op.nextArgs phase).Rel orig (X86.step op.instr s) := by
  cases op with
  | push reg len =>
    simp only [PrepareOp.instr, PrepareOp.nextArgs]
    rw [save_step s live]
    simpa [ArgCase.Rel] using roles
  | allocate =>
    simp only [PrepareOp.instr, PrepareOp.nextArgs]
    rw [allocate_step s live]
    simpa [ArgCase.Rel] using roles
  | move dst src =>
    have variants : (dst = .rbx ∧ src = .rdi ∧ phase = .active) ∨
        (dst = .rdi ∧ src = .rsp ∧ phase = .captured) := by
      cases dst <;> cases src <;> simp_all [PrepareOp.argsOk]
    rcases variants with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp only [PrepareOp.nextArgs, PrepareOp.instr] <;> rw [move_step s live]
    · refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
      · simpa using roles.2.1 (Or.inl rfl)
      · simpa using roles.2.1 (Or.inl rfl)
      · simpa using roles.2.2 (by decide)
    · refine ⟨fun _ => ?_, fun h => ?_, fun _ => ?_⟩
      · simpa using roles.1 (by decide)
      · cases h with
        | inl h => cases h
        | inr h => cases h
      · simpa using roles.2.2 (by decide)
  | header off value len =>
    simp only [PrepareOp.instr, PrepareOp.nextArgs]
    rw [header_step s live]
    exact roles
  | load src off len =>
    have unchanged : (PrepareOp.load src off len).nextArgs phase = phase := by cases src <;> rfl
    simp only [PrepareOp.instr, unchanged]
    rw [load_step s live]
    simpa [ArgCase.Rel] using roles
  | store off =>
    simp only [PrepareOp.instr, PrepareOp.nextArgs]
    rw [store_step s live]
    exact roles
  | lea =>
    have staged : phase = .inputStaged := by simpa [PrepareOp.argsOk] using ok
    subst phase
    simp only [PrepareOp.instr, PrepareOp.nextArgs]
    rw [lea_step s live]
    refine ⟨fun _ => ?_, fun h => ?_, fun h => False.elim (h rfl)⟩
    · simpa using roles.1 (by decide)
    · cases h with
      | inl h => cases h
      | inr h => cases h

theorem PrepareOp.operand_scope (op : PrepareOp) (phase : ArgCase)
    (base target : Val) (branch : UInt32) (orig s : Cpu) (authority : Authority)
    (entry : Entry base target branch orig authority)
    (stack : s.regs.get .rsp = orig.regs.get .rsp - BitVec.ofNat 64 removed)
    (roles : phase.Rel orig s) (ok : op.argsOk phase = true) (valid : op.Valid removed) :
    ∃ operands, wrapperAccesses op.instr s = some operands ∧ dataOwned (scope base target orig) operands := by
  have geo := geometry orig entry.stackBelow
  have stackWrite (address : Val) (off : Nat) (eq : address = locals orig + BitVec.ofNat 64 off)
      (fits : off + 8 ≤ 152) :
      dataOwned (scope base target orig) [⟨true, address, 8⟩] := by
    subst address
    apply dataOwned_write
    intro p there
    exact Or.inl (geo.localInside.contained p
      (access_subregion ⟨locals orig,152⟩ geo.localValid true off 8 fits p there))
  cases op with
  | push reg len =>
    change removed + 8 ≤ 152 at valid
    refine ⟨_, rfl, stackWrite _ (152-(removed+8)) ?_ (by omega)⟩
    rw [stack]
    exact push_address orig removed valid
  | allocate => exact ⟨[], rfl, dataOwned_nil _⟩
  | move dst src => exact ⟨[], rfl, dataOwned_nil _⟩
  | header off value len =>
    change off + 8 ≤ removed ∧ removed ≤ 152 at valid
    refine ⟨[⟨true,s.regs.get .rsp + BitVec.ofNat 64 off,8⟩], ?_,
      stackWrite _ (152-removed+off) ?_ (by omega)⟩
    · simp [wrapperAccesses, dataAccesses, operandAccess, PrepareOp.instr, adr, Ea.addr, Ea.offset, Discv5.Reseed.X86_64.header]
    · rw [stack, slot_address orig removed off valid.2]
  | load src off len =>
    have choices : (src = .rbx ∧ phase = .captured ∧ 112 ≤ off ∧ off + 8 ≤ 144) ∨
      (src = .rsi ∧ phase = .captured ∧ off + 8 ≤ 32) := by
      cases src <;> simp_all [PrepareOp.argsOk, Bool.and_eq_true]
    rcases choices with ⟨rfl,rfl,lo,hi⟩ | ⟨rfl,rfl,hi⟩
    · refine ⟨[⟨false,s.regs.get .rbx + BitVec.ofNat 64 off,8⟩], ?_, dataOwned_read ?_⟩
      · simp [wrapperAccesses, dataAccesses, operandAccess, PrepareOp.instr, adr, Ea.addr, Ea.offset, Discv5.Reseed.X86_64.load]
      · intro p atByte
        have cast : BitVec.ofNat 64 off = 112#64 + BitVec.ofNat 64 (off - 112) := by
          rw [← BitVec.ofNat_add]
          congr 1
          omega
        rw [roles.1 (by decide), cast, ← BitVec.add_assoc] at atByte
        exact Or.inr (Or.inr (access_subregion (keyRegion orig) entry.keyValid false (off-112) 8
          (by change off - 112 + 8 ≤ 32; omega) p atByte))
    · refine ⟨[⟨false,s.regs.get .rsi + BitVec.ofNat 64 off,8⟩], ?_, dataOwned_read ?_⟩
      · simp [wrapperAccesses, dataAccesses, operandAccess, PrepareOp.instr, adr, Ea.addr, Ea.offset, Discv5.Reseed.X86_64.load]
      · intro p atByte
        rw [roles.2.2 (by decide)] at atByte
        exact Or.inl (Or.inr (Or.inr (Or.inr
          (access_subregion (entropyRegion orig) entry.entropyValid false off 8 hi p atByte))))
  | store off =>
    change off + 8 ≤ removed ∧ removed ≤ 152 at valid
    refine ⟨[⟨true,s.regs.get .rsp + BitVec.ofNat 64 off,8⟩], ?_,
      stackWrite _ (152-removed+off) ?_ (by omega)⟩
    · simp [wrapperAccesses, dataAccesses, operandAccess, PrepareOp.instr, adr, Ea.addr, Ea.offset, Discv5.Reseed.X86_64.store]
    · rw [stack, slot_address orig removed off valid.2]
  | lea => exact ⟨[], rfl, dataOwned_nil _⟩

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

def PrepareOp.publicOperands (op : PrepareOp) (orig : Cpu) (removed : Nat) : List DataAccess :=
  let sp := orig.regs.get .rsp - BitVec.ofNat 64 removed
  match op with
  | .push .. => [⟨true,sp - 8#64,8⟩]
  | .header off .. | .store off => [⟨true,sp + BitVec.ofNat 64 off,8⟩]
  | .load .rbx off _ => [⟨false,orig.regs.get .rdi + BitVec.ofNat 64 off,8⟩]
  | .load .rsi off _ => [⟨false,orig.regs.get .rsi + BitVec.ofNat 64 off,8⟩]
  | _ => []

theorem PrepareOp.public_observation (op : PrepareOp) (phase : ArgCase) (orig s : Cpu)
    (sp : s.regs.get .rsp = orig.regs.get .rsp - BitVec.ofNat 64 removed)
    (roles : phase.Rel orig s) (ok : op.argsOk phase = true) :
    wrapperAccesses op.instr s = some (op.publicOperands orig removed) := by
  cases op with
  | push reg len =>
    simp only [PrepareOp.instr, PrepareOp.publicOperands, save, wrapperAccesses,dataAccesses,sp]
    rfl
  | allocate => rfl
  | move dst src => rfl
  | header off value len =>
    simp [PrepareOp.instr, PrepareOp.publicOperands, Discv5.Reseed.X86_64.header,
      wrapperAccesses, dataAccesses, operandAccess, adr, Ea.addr, Ea.offset, sp]
  | store off =>
    simp [PrepareOp.instr, PrepareOp.publicOperands, Discv5.Reseed.X86_64.store,
      wrapperAccesses, dataAccesses, operandAccess, adr, Ea.addr, Ea.offset, sp]
  | load src off len =>
    have choices : (src = .rbx ∨ src = .rsi) ∧ phase = .captured := by
      cases src <;> simp_all [PrepareOp.argsOk, Bool.and_eq_true]
    obtain ⟨joined, rfl⟩ := choices
    rcases joined with rfl | rfl
    · simp [PrepareOp.instr, PrepareOp.publicOperands, Discv5.Reseed.X86_64.load,
        wrapperAccesses, dataAccesses, operandAccess, adr, Ea.addr, Ea.offset, roles.1 (by decide)]
    · simp [PrepareOp.instr, PrepareOp.publicOperands, Discv5.Reseed.X86_64.load,
        wrapperAccesses, dataAccesses, operandAccess, adr, Ea.addr, Ea.offset, roles.2.2 (by decide)]
  | lea => rfl

def preparationTrace (base : Val) (orig : Cpu) (pc removed : Nat) : List PrepareOp → List Event
  | [] => []
  | op :: rest =>
    (base + BitVec.ofNat 64 pc,op.instr,op.publicOperands orig removed) ::
      preparationTrace base orig (pc + op.instr.len) (removed + op.consumed) rest

end Discv5.Reseed.X86_64
