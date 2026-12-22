import ImportedProofs.Discv5PacketEncode.LinuxSeal.UserSchedule
import ImportedProofs.Discv5PacketEncode.LinuxSeal.PathResources
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserSchedule
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserSchedule

namespace Discv5.PacketSeal.RISCV64

open LeanRV64D
open Discv5.MessageDecrypt.RISCV64 (ghash_schedule_in_user_mode)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell address_reconstruct)
open Crypto.HMACSHA256.RISCV64 (within_scope allPerm_eq_of_perm)
open Crypto.AES128GCMAE.RISCV64 (aesBase hashBase)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded codeBytes)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64
open Discv5.SendWhoareyou.RISCV64 (ctr_schedule_in_user_mode ctr_decoded_width)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

private theorem join {layout : TranslatedMemory} {ordinary : Addr → Prop} {a b c : RegisterMachine}
    {pa pb : List (Option (PeerWrite layout ordinary))} {aa ab : List instruction}
    (first : PeerLocalPath layout ordinary a pa aa b) (next : PeerLocalPath layout ordinary b pb ab c) :
    PeerLocalPath layout ordinary a (pa ++ pb) (aa ++ ab) c := by
  induction first with
  | nil => exact next
  | cons ran frame _ ih => exact .cons ran frame (ih next)

private theorem aes_live_code {base : Addr} (call : Invocation base) {a b : CPU}
    {P : Addr → Prop} (held : ∀ p, call.scope.protected p → P p) (same : BorrowAgreement P a b) (code : CtrCodeLoaded (aesBase base) a.mem) :
    CtrCodeLoaded (aesBase base) b.mem := by
  refine ⟨?_, ?_⟩
  · intro r i fits
    exact (congrArg UInt8.ofBitVec (read8_of_cell _
      (same.memory _ (held _ (cipher_held call r i (by omega)))).symm)).trans (code.bytes r i fits)
  · intro r i fits
    unfold Arm64.Memory.perm
    rw [← same.memory _ (held _ (cipher_held call r i (by omega)))]
    exact code.readOnly r i fits

private theorem aes_executable {base : Addr} (call : Invocation base)
    (r : CtrRoutine) (pc : Addr) (op : Crypto.AES128CTR.RISCV64.Op)
    (decoded : r.decode (pc - r.address (aesBase base)).toNat = some op) :
    call.cpu.mem.canExec pc 4 = true := by
  have positive := ctr_decoded_width decoded
  have fits := r.decode_extent decoded
  let off := (pc - r.address (aesBase base)).toNat
  have atPC : pc = r.address (aesBase base) + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  rw [atPC, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp ((call.cipherPlacement r).executable) _ (by dsimp only [off] at *; omega)

set_option maxRecDepth 20000 in
theorem native_path_in_user_mode {base : Addr} (call : Invocation base) {s out live : CPU}
    {events : List (List Access)} (path : NativePath call s events out)
    {P : Addr → Prop} (held : ∀ a, call.scope.protected a → P a)
    (schedule : MemorySchedule P)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (seen : ∀ p, layout.observed p → P p)
    (platform : PeerPlatform layout ordinary entered call.cpu)
    (view : VirtualState layout m live) (agree : BorrowAgreement P s live)
    (system : SystemRegistersAgree entered m) (rights : SamePermission call.cpu live)
    (metadata : RAMFrame ordinary entered m) (tick : Nat)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ actual final asts, PeerLocalPath layout ordinary m peers asts final ∧
      VirtualState layout final actual ∧ BorrowAgreement P out actual ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ NativeEffects m final ∧ SamePermission call.cpu actual := by
  have extend {middle finish : CPU} {front : List (List Access)}
      {m : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
       :
      (∃ actual next asts, PeerLocalPath layout ordinary m (peers.take front.length) asts next ∧
        VirtualState layout next actual ∧ BorrowAgreement P middle actual ∧
        SystemRegistersAgree m next ∧ RAMFrame ordinary m next ∧ NativeEffects m next ∧ SamePermission call.cpu actual) →
      (∀ actual next, VirtualState layout next actual → BorrowAgreement P middle actual →
        SystemRegistersAgree m next → RAMFrame ordinary m next → SamePermission call.cpu actual →
        ∃ finalCPU final asts, PeerLocalPath layout ordinary next (peers.drop front.length) asts final ∧
          VirtualState layout final finalCPU ∧ BorrowAgreement P finish finalCPU ∧
          SystemRegistersAgree next final ∧ RAMFrame ordinary next final ∧ NativeEffects next final ∧ SamePermission call.cpu finalCPU) →
      ∃ actual final asts, PeerLocalPath layout ordinary m peers asts final ∧
        VirtualState layout final actual ∧ BorrowAgreement P finish actual ∧
        SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ NativeEffects m final ∧ SamePermission call.cpu actual := by
    rintro ⟨actual, next, a, first, v, k, sys, ram, eff, p⟩ continuePath
    obtain ⟨out, final, b, more, v, k, sys', ram', eff', p⟩ := continuePath actual next v k sys ram p
    have joined := join first more
    rw [List.take_append_drop] at joined
    exact ⟨out, final, a ++ b, joined, v, k, sys.trans sys', ram.trans ram', eff.trans eff', p⟩
  induction path generalizing live m tick peers with
  | done =>
    cases peers with
    | nil => exact ⟨live, m, [], .nil _, view, agree, fun _ _ => rfl, RAMFrame.refl _ _, .refl _, rights⟩
    | cons => simp at ticks
  | @wrapper s mid out front back ran perms _ ih =>
    have split : peers.length = front.length + back.length := by simpa using ticks
    have bound : front.length ≤ peers.length := by omega
    have first := seal_serial_in_user_mode ran schedule scheduleRights
      (fun i h => held _ (wrapper_held call i (by omega)))
      (fun e h a hit => fun i fit => held _ (within_scope (ran.borrowed_accesses perms e h a hit) i fit))
      call.aligned call.wrapperPlacement.executable seen platform view agree system rights metadata tick
      (peers.take front.length) (by simp [List.length_take, Nat.min_eq_left bound])
    apply extend (front := front) (peers := peers) first
    intro actual next v k sys ram rights
    exact ih v k (system.trans sys) rights (metadata.trans ram) (tick + front.length)
      (peers.drop front.length) (by simp [split])
  | @aes s mid out front back ran perms code _ _ ih =>
    have split : peers.length = front.length + back.length := by simpa using ticks
    have bound : front.length ≤ peers.length := by omega
    obtain ⟨actual, scheduled, same⟩ := ran.scheduled schedule tick agree
      (fun e h a hit => fun i fit => held _ (within_scope (ran.borrowed_accesses perms e h a hit) i fit))
      (fun r i h => held _ (cipher_held call r i (by omega)))
    have codeScope (p : Addr) (member : codeBytes (aesBase base) p) : P p := by
      obtain ⟨r, i, fit, rfl⟩ := member
      exact held _ (cipher_held call r i fit)
    obtain ⟨next, asts, first, v, sys, ram, effect, pr⟩ :=
      ctr_schedule_in_user_mode scheduled (aes_live_code call held agree code) codeScope scheduleRights
        (aes_executable call) seen platform view system rights metadata (peers.take front.length)
        (by simp [List.length_take, Nat.min_eq_left bound])
    apply extend (front := front) (peers := peers) ⟨_, _, _, first.native, v, same, sys, ram, effect, pr⟩
    intro actual next v k sys ram rights
    exact ih v k (system.trans sys) rights (metadata.trans ram) (tick + front.length)
      (peers.drop front.length) (by simp [split])
  | @hash s mid out ops front back ran perms code fetch _ _ ih =>
    have split : peers.length = front.length + back.length := by simpa using ticks
    have bound : front.length ≤ peers.length := by omega
    have protectedCode (i : Nat) (fit : i < byteLength AES128GHASH.RV64.imageBytes) :=
      held _ (hash_held call i (by omega : i < byteLength AES128GHASH.RV64.imageBytes + 2))
    have liveCode : AES128GHASH.RV64.loaded (hashBase base) live := by
      intro i within
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ (protectedCode i within)).symm)).trans
        (code i within)
    obtain ⟨actual, scheduled, same⟩ := ran.scheduled schedule protectedCode
      (fun e h a hit => fun i fit => held _ (within_scope (ran.borrowed_accesses perms e h a hit) i fit)) tick live agree
    obtain ⟨next, asts, first, v, sys, ram, effect, pr⟩ :=
      ghash_schedule_in_user_mode scheduled liveCode fetch.align protectedCode scheduleRights
        call.hashPlacement.executable seen platform view system rights metadata (peers.take front.length)
        (by simp [List.length_take, Nat.min_eq_left bound])
    apply extend (front := front) (peers := peers) ⟨_, _, _, first, v, same, sys, ram, effect, pr⟩
    intro actual next v k sys ram rights
    exact ih v k (system.trans sys) rights (metadata.trans ram) (tick + front.length)
      (peers.drop front.length) (by simp [split])

end Discv5.PacketSeal.RISCV64
