import ImportedProofs.Discv5PacketEncode.LinuxSeal.NativeSchedule
import ImportedProofs.Discv5ReseedRISCV64.Trace

namespace Discv5.PacketSeal.RISCV64
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Access Addr CPU memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op CtrNativeRun CtrCodeLoaded)
open Crypto.AES128GCMAE.RISCV64 (instructions aesBase hashBase)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64 (nativeObservation fetchGranules)
open AES128GHASH.RV64 (GhashOp Replay loaded imageBytes fetch_site)

private abbrev Observed (scope : BorrowScope) (groups : List (List Access)) :=
  ∀ group ∈ groups, ∀ a ∈ group, ∀ e ∈ nativeObservation a, CallAccess scope (memoryEvent e)

private theorem granules {scope : BorrowScope} {pc : Addr} {width : Nat}
    (held : ∀ j < 4, scope.protected (pc + BitVec.ofNat 64 j)) :
    ∀ e ∈ fetchGranules pc width, CallAccess scope (memoryEvent e) := by
  have one (n : Nat) (h : n ≤ 4) : CallAccess scope (memoryEvent (.fetch pc n)) :=
    ⟨fun _ ⟨i, hi, eq⟩ => eq ▸ held i (by change i < n at hi; omega), by simp [memoryEvent],
      by simp [memoryEvent], by simp [memoryEvent]⟩
  have high : CallAccess scope (memoryEvent (.fetch (pc + 2#64) 2)) :=
    by
      refine ⟨?_, by simp [memoryEvent], by simp [memoryEvent], by simp [memoryEvent]⟩
      rintro _ ⟨i, hi, rfl⟩
      change i < 2 at hi
      change scope.protected (pc + 2#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact held (2 + i) (by omega)
  intro e member
  unfold fetchGranules at member
  split at member
  · simp only [List.mem_singleton] at member
    exact member ▸ one 4 (by decide)
  · split at member
    · simp only [List.mem_singleton] at member
      exact member ▸ one 2 (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      exact member.elim (fun eq => eq ▸ one 2 (by decide)) (fun eq => eq ▸ high)

private theorem transport {scope : BorrowScope} {start : Addr} {a : Access}
    (nominal : CallAccess scope (memoryEvent a))
    (address : ∀ p n, a = .fetch p n → p = start)
    (held : ∀ j < 4, scope.protected (start + BitVec.ofNat 64 j)) :
    ∀ e ∈ nativeObservation a, CallAccess scope (memoryEvent e) := by
  cases a with
  | fetch pc n =>
    simpa only [nativeObservation, address pc n rfl] using granules (width := n) held
  | read | write =>
    intro e h
    simp only [nativeObservation, List.mem_singleton] at h
    exact h ▸ nominal

private theorem ctr_fetch_pc {s : CPU} {op : Op} {p : Addr} {n : Nat}
    (h : Access.fetch p n ∈ op.accesses s) : p = s.pc := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar instr =>
          cases hop : instr.op <;> simp_all [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
            Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
            Crypto.RISCV64.Op.accesses]
        | sub | lui | jal =>
          simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
            Crypto.HMACSHA256.RISCV64.Op.accesses] at h
          exact h.1
      | addImmediateWord =>
        simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses] at h
        exact h.1
    | mul | sltu =>
      simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses] at h
      exact h.1
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative =>
    simp [Op.accesses] at h
    exact h.1

private theorem wrapper_observations {base : Addr} (call : Invocation base) {s out : CPU}
    {groups : List (List Access)} (run : Serial base s groups out)
    (perms : ScopedPermissions call.scope s.mem) : Observed call.scope groups := by
  induction run with
  | nil => simp [Observed]
  | @step s out op off tail decoded pc _ _ site _ ih =>
    have fits := site.fits
    have allowed := site.permitted
    intro group atGroup a member
    rcases List.mem_cons.mp atGroup with rfl | later
    · apply transport (permitted_access_borrow perms _ (List.all_eq_true.mp allowed _ member))
      · exact fun p n eq => ctr_fetch_pc (eq ▸ member)
      · have minimum : 2 ≤ op.width := by
          have included : decoded.bytes ∈ instructions :=
            (congrArg (decoded.bytes ∈ ·) decoded.partition).mpr
              (List.mem_append_right _ List.mem_cons_self)
          have all : instructions.all (fun b => decide (2 ≤ b.size)) = true := by decide +kernel
          exact decoded.size ▸ of_decide_eq_true (List.all_eq_true.mp all _ included)
        intro j within
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact wrapper_held call _ (by omega)
    · exact ih (perms.preserved (op.permissions s)) group later a member

theorem ctr_observations {base : Addr} {scope : BorrowScope}
    (owned : ∀ p, Crypto.AES128CTR.RISCV64.codeBytes base p → scope.protected p) {s out : CPU}
    {groups : List (List Access)} (run : CtrNativeRun base s groups out)
    (perms : ScopedPermissions scope s.mem) (code : CtrCodeLoaded base s.mem) :
    Observed scope groups := by
  induction run with
  | nil => simp [Observed]
  | @step s out r op tail fetched allowed _ ih =>
    intro group atGroup a member
    rcases List.mem_cons.mp atGroup with rfl | later
    · apply transport (permitted_access_borrow perms _ (List.all_eq_true.mp allowed _ member))
      · exact fun p n eq => ctr_fetch_pc (eq ▸ member)
      · let offset := (s.pc - r.address base).toNat
        have atPC : s.pc = r.address base + BitVec.ofNat 64 offset :=
          (Crypto.ARM64.Imported.address_reconstruct _ _).symm
        obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
        have parse : r.decode offset = some op := by
          have same := Option.some.inj ((r.fetch_loaded code atPC (s.pc - r.address base).isLt parsed).symm.trans fetched)
          simpa only [← same] using parsed
        have fits := r.decode_extent parse
        have minimum := Discv5.SendWhoareyou.RISCV64.ctr_decoded_width parse
        intro j within
        rw [atPC, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact owned _ ⟨r,offset + j,by omega,rfl⟩
    · exact ih (perms.preserved (op.permissions s)) (code.after_step allowed) group later a member

private theorem ghash_fetch_pc {s : CPU} {op : GhashOp} {p : Addr} {n : Nat}
    (h : Access.fetch p n ∈ op.accesses s) : p = s.pc := by
  cases op with
  | aes inner => exact ctr_fetch_pc (op := inner) h
  | mask => simp [GhashOp.accesses] at h; exact h.1

private theorem hash_observations {base : Addr} (call : Invocation base) {s out : CPU}
    {ops : List GhashOp} {groups : List (List Access)} (run : Replay (hashBase base) s ops groups out)
    (perms : ScopedPermissions call.scope s.mem) (code : loaded (hashBase base) s)
    (grants : Crypto.Poly1305.RISCV64.CodeGrants imageBytes (hashBase base) s) :
    Observed call.scope groups := by
  induction run with
  | nil => simp [Observed]
  | @step s out op ops tail fetched allowed _ ih =>
    intro group atGroup a member
    rcases List.mem_cons.mp atGroup with rfl | later
    · apply transport (permitted_access_borrow perms _ (List.all_eq_true.mp allowed _ member))
      · exact fun p n eq => ghash_fetch_pc (eq ▸ member)
      · obtain ⟨off, pc, ⟨site⟩⟩ := fetch_site code fetched
        have split := congrArg byteLength site.partition
        have atOffset : off = byteLength site.before := by simpa using site.address
        simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append,
          Array.length_toList] at split
        have fits : off + op.width ≤ byteLength imageBytes := by
          change byteLength imageBytes = byteLength site.before + (site.bytes.size + byteLength site.after) at split
          rw [atOffset, ← site.size, split]
          omega
        have member : site.bytes ∈ imageBytes := (congrArg (site.bytes ∈ ·) site.partition).mpr
          (List.mem_append_right _ List.mem_cons_self)
        have all : imageBytes.all (fun b => decide (2 ≤ b.size)) = true := by decide +kernel
        have minimum : 2 ≤ op.width := site.size ▸ of_decide_eq_true (List.all_eq_true.mp all _ member)
        intro j within
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hash_held call _ (by omega)
    · exact ih (perms.preserved (op.permissions s)) (AES128GHASH.RV64.code_loaded_after code grants allowed)
        (AES128GHASH.RV64.code_grants_after grants op) group later a member

theorem NativePath.native_observations {base : Addr} {call : Invocation base} {s out : CPU}
    {events : List (List Access)} (path : NativePath call s events out) :
    Observed call.scope events := by
  induction path with
  | done => simp [Observed]
  | wrapper run perms _ ih =>
    intro group member
    exact (List.mem_append.mp member).elim (wrapper_observations _ run perms group) (ih group)
  | aes run perms code _ _ ih =>
    intro group member
    exact (List.mem_append.mp member).elim (ctr_observations
      (fun p ⟨r,i,fit,eq⟩ => eq ▸ cipher_held call r i fit) run perms code group) (ih group)
  | hash run perms code grants _ _ ih =>
    intro group member
    exact (List.mem_append.mp member).elim (hash_observations _ run perms code grants group) (ih group)

end Discv5.PacketSeal.RISCV64
