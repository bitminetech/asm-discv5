import ImportedProofs.Secp256k1Sign.DatagramCallerTextARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within)
open Discv5.Bucket.ARM64 (write64_outside)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


open SendMessage (Layout Every)
open Bucket.ARM64 (Access)

variable {l : Layout} {initial s t : State} {ops : List Access}
  {stop : Address} {m : Memory}

section
open OnMessagePacket.ARM64

theorem message_keep (path : Replay initial.pc stop s ops t)
    (owned : Every (Allowed l initial) ops)
    (loaded : ImageLoaded initial.pc m)
    (apart : ∀ q, (callerCode initial).Contains q → ¬localByte l initial q)
    (stable : ∀ q, (callerCode initial).Contains q → s.mem.cells q = m.cells q)
    (q : Address) (outside : ¬localByte l initial q) : t.mem.cells q = s.mem.cells q := by
  induction path with
  | done => rfl
  | @next s t i tail live inside fetched rest ih =>
    cases owned with
    | cons a b =>
      have fetch := a.fetch
      rw [observe_pc] at fetch
      have lo : initial.pc.toNat%4 = 0 := by simpa [sitePC] using (loaded 0).1
      have form := handler_fetch (r := callerCode initial) (n := 55) lo rfl
        (by simpa using fetch 0 (by decide)) fetched
        (fun j op hit => by
          have hx := (fetch_image loaded j).symm.trans hit
          cases hx
          exact message_ops j)
        (fun k hk => stable _ (fetch k hk))
      have writes := a.write.inside
      have effect := handler_effect (program initial.pc) s i form writes
      exact (ih b (fun p hp => (effect p (apart p hp)).trans (stable p hp))).trans (effect q outside)

end

section
open OnHandshake.ARM64

theorem handshake_keep (path : Replay initial.pc stop s ops t)
    (owned : Every (Allowed l initial) ops)
    (loaded : ImageLoaded initial.pc m)
    (apart : ∀ q, (callerCode initial).Contains q → ¬localByte l initial q)
    (stable : ∀ q, (callerCode initial).Contains q → s.mem.cells q = m.cells q)
    (q : Address) (outside : ¬localByte l initial q) : t.mem.cells q = s.mem.cells q := by
  induction path with
  | done => rfl
  | @next s t i tail live inside fetched rest ih =>
    cases owned with
    | cons a b =>
      have fetch := a.fetch
      rw [observe_handshake,observe_pc] at fetch
      have lo : initial.pc.toNat%4 = 0 := by simpa [sitePC] using (loaded 0).1
      have form := handler_fetch (r := callerCode initial) (n := 106) lo rfl
        (by simpa using fetch 0 (by decide)) fetched
        (fun j op hit => by
          have hx := (fetch_image loaded j).symm.trans hit
          cases hx
          exact handshake_ops j)
        (fun k hk => stable _ (fetch k hk))
      have writes := a.write.inside
      rw [observe_handshake] at writes
      have effect := handler_effect (program initial.pc) s i form writes
      exact (ih b (fun p hp => (effect p (apart p hp)).trans (stable p hp))).trans (effect q outside)

end

end Discv5.OnDatagram.ARM64
