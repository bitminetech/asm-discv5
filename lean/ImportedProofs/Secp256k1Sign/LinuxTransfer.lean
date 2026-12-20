import ImportedProofs.Secp256k1Sign.LinuxTrace

namespace Discv5.IDSign.RISCV64.Linux
open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.RISCV64.SailPort
open Crypto.Secp256k1 Crypto.Secp256k1.Sign
open Crypto.Secp256k1.Sign.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Secp256k1.PointAdd.RISCV64 (fieldImage)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)
set_option maxRecDepth 40000
set_option maxHeartbeats 5200000

variable {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop}

theorem retire {scope : BorrowScope} {c : Nested base}
    {s out initial : CPU} {events : List (List Access)}
    {m entered : RegisterMachine} {tick : Nat} {env : MemorySchedule scope.protected}
    (loan : Loan c scope)
    (run : Interleaved base env tick s events out)
    (placement : LinuxText base initial) (live : Live base s)
    (scheduleRights : ∀ n q, SamePermission q (q.write (env.advance n q)))
    (seen : ∀ a, layout.observed a → scope.protected a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, Trace base layout ordinary m peers events asts final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission initial out := by
  have held (p) (hp : linkedText base p) : scope.protected p := loan.held p (.inl (.inl hp))
  induction run generalizing m peers with
  | empty =>
    cases peers with
    | nil => exact ⟨m, [], .curve (.nil _) (.refl _), view, fun _ _ => rfl, RAMFrame.refl _ _, rights⟩
    | cons => simp at ticks
  | parent run =>
    obtain ⟨final, asts, trace, effects, after⟩ := (signer base).run run live.loaded.parent scheduleRights
      loan.text.parent placement.parent.aligned placement.parent.executable seen platform
      view system rights metadata peers ticks
    exact ⟨final, asts, .curve trace effects, after⟩
  | product run =>
    obtain ⟨final, asts, trace, effects, after⟩ := (multiply (base + destination .multiply)).run run live.loaded.product scheduleRights
      loan.text.product placement.product.aligned placement.product.executable seen platform
      view system rights metadata peers ticks
    exact ⟨final, asts, .curve trace effects, after⟩
  | inverse run =>
    obtain ⟨final, asts, trace, effects, after⟩ := (affine (base + destination .affine)).run run live.loaded.inverse scheduleRights
      loan.text.inverse placement.inverse.aligned placement.inverse.executable seen platform
      view system rights metadata peers ticks
    exact ⟨final, asts, .curve trace effects, after⟩
  | @field j k s ev t active run =>
    have placed := placement.field j active
    obtain ⟨final, asts, trace, effects, after⟩ := (field_checked (fieldKind j) (fieldAddr base j)).run
      (field_schedule run) (live.field_loaded j active) scheduleRights
      (fun _ => loan.text.field j active) (fun _ => placed.1) (fun _ => placed.2) seen platform
      view system rights metadata peers ticks
    exact ⟨final, asts, .curve trace effects, after⟩
  | digest fetches run =>
    obtain ⟨final, asts, trace, after⟩ := retire_mac run live.digest placement.shaFits placement.shaAligned
      (fun p hp => held p (.inl (.inl hp))) (fun p hp => held p (.inr (.inl hp)))
      fetches scheduleRights seen platform view system rights metadata peers ticks
    exact ⟨final, asts, .mac trace, after⟩
  | @join k s first u last t left _ a b =>
    rw [List.length_append] at ticks
    obtain ⟨mid, xs, front, next, stable, frame, perms⟩ :=
      a live view system rights metadata (peers.take first.length) (by rw [List.length_take]; omega)
    obtain ⟨final, ys, back, after, sys, kept, lastRights⟩ :=
      b (live.after loan placement left.keeps_text) next (system.trans stable) perms (metadata.trans frame)
        (peers.drop first.length) (by rw [List.length_drop]; omega)
    have all := Trace.join front back
    rw [List.take_append_drop] at all
    exact ⟨final, xs ++ ys, all, after, stable.trans sys, frame.trans kept, lastRights⟩

end Discv5.IDSign.RISCV64.Linux
