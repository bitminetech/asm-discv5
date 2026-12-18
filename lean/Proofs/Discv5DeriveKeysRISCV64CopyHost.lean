import Proofs.Discv5DeriveKeysRISCV64DigestRun

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission
  NativeEffects applyPeer applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects
  frame_widen nativeObservation nativeCopyObservation fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}
  {m n out : RegisterMachine} {tick : Nat}

variable {w : World} {env : w.Environment} {xs ys : List (List Access)}

open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion input output pointer sourcePointer
  outputBacking trace_pcs)
open Discv5.Reseed.RISCV64 (CopyPeerAuthority applyHistory scheduledCopy actualCopyTrace
  copyObservation_safe)
variable {piece : Piece} {p : Placement} {ev : List Discv5.Copy.RISCV64.Access}

/-- Fixed page tables, RAM and privilege-mode assumptions for the three copy
regions. All register arguments and code bytes are established at the call. -/
structure CopyHost (w : World) (p : Placement) : Prop where
  mapping : ∀ piece, CopyMapping w.memory p piece w.initial
  ram : ∀ a, w.ordinary a → p.ordinary a
  stores : ∀ piece a, (nativeDest piece w.initial).Contains a → w.memory.owned (w.memory.backing a)
  user : ∀ piece m, SystemRegistersAgree w.entered m → RAMFrame w.ordinary w.entered m →
    LinuxBoundary p m (codeRegion (copyBase w.initial))
      (nativeSource piece w.initial) (nativeDest piece w.initial)

theorem Live.history (h : Live w m s) (peers : List (Option (PeerWrite w.memory w.ordinary))) :
    Live w (applyHistory peers m) s := by
  induction peers with
  | nil => exact h
  | cons peer _ ih => exact ih.peer peer

structure CopyAccess (w : World) (p : Placement) (m : RegisterMachine) : Prop where
  code : ∀ a, (codeRegion (copyBase w.initial)).Contains a → w.memory.observed a
  source : ∀ a, (input m).Contains a → w.memory.observed a
  destination : ∀ a, (output m).Contains a → w.memory.observed a
  authority : ∀ peer : PeerWrite w.memory w.ordinary, CopyPeerAuthority p (copyBase w.initial) m peer
  writes : ∀ a, outputBacking p m a.toNat → w.ordinary a

private theorem location {r : Discv5.Baseline.Region} (valid : r.Valid) {i : Nat} (hit : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have fit : r.base.toNat + r.size ≤ 2 ^ 64 := valid
  unfold Discv5.Baseline.Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

theorem CopyHost.access (host : CopyHost w p) (site : CopySite piece w.initial s)
    (live : Live w m s) (call : CopyRun piece w.initial s t w.memory p m out ev) :
    CopyAccess w p m := by
  have g := host.mapping piece
  obtain ⟨dst, src, len, _⟩ := site.registers live.view
  have source : input m = nativeSource piece w.initial := by rw [input, src, len]; rfl
  have target : output m = nativeDest piece w.initial := by rw [output, dst, len]; rfl
  have code : ∀ a, (codeRegion (copyBase w.initial)).Contains a → w.memory.observed a := g.code
  have reads : ∀ a, (input m).Contains a → w.memory.observed a := by
    rw [source]; exact g.source
  have stores : ∀ a, (output m).Contains a → w.memory.observed a := by
    rw [target]; exact g.destination
  refine ⟨code, reads, stores, ?_, ?_⟩
  · intro peer
    refine ⟨host.ram _ peer.writable, ?_, ?_, ?_⟩
    · intro a hit; rw [g.mapping]; exact peer.apart a (code a hit)
    · intro a hit; rw [g.mapping]; exact peer.apart a (reads a hit)
    · rintro ⟨i, fit, clash⟩
      rw [g.mapping] at clash
      exact peer.apart _ (stores _ (location call.entry.outputFit fit)) (BitVec.eq_of_toNat_eq clash.symm)
  · rintro a ⟨i, fit, same⟩
    have inside := location call.entry.outputFit fit
    rw [g.mapping] at same
    rw [BitVec.eq_of_toNat_eq same]
    exact w.platform.ownsOrdinary _ (host.stores piece _ (target ▸ inside))


end Discv5.DeriveKeys.RISCV64
