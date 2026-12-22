import ImportedProofs.Secp256k1Sign.DatagramJointRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

open Discv5.PacketDecode.RISCV64 (Timeline ticks budget)
open Discv5.Reseed.RISCV64 (projectedMemory)
open Discv5.RecordChange.RISCV64 (exitState WrapperReturnABI)

variable {g : Decoder} {plan : Timeline g.layout g.ordinary} {ops : List instruction}
  {events : List PacketDecode.RISCV64.Observation} {v f : RegisterMachine} {u w : CPU}
  {a : Landing g r.link r.initial.pc (frameSP r.initial) b i (toDecoder r.link r.initial.pc u) v}


variable {place : Bucket.RISCV64.Placement} {msg : Delivery}

open Discv5.Reseed.RISCV64 (PeerWrite NativeEffects applyPeer_effects)

theorem ScheduledLocal.control {base code peers tr}
    (path : ScheduledLocal layout ordinary l base m peers code tr n) :
    NativeEffects m n := by
  induction path with
  | nil => exact .refl _
  | cons _ _ _ _ _ _ effects _ ih => exact ((applyPeer_effects _ _).trans effects).trans ih

theorem Runtime.return_control {h tick} (path : r.returnPath tick m s n h) :
    NativeEffects m n := by
  cases h with
  | message => exact ScheduledLocal.control path
  | whoareyou => exact ScheduledLocal.control path
  | handshake =>
    change n = m at path
    subst n
    exact .refl _

variable {q : Ticket r p g place b i} {a : Through q}
  {tr : Option ChildTrace} {out : RegisterMachine} {final : CPU} {rest : List Access}

/-- Caller retirements leave the Sail control fields unchanged. The selected
    handler accounts for its own calls and published effects. -/
def DirectEffects (a : Through q) (tr : Option ChildTrace) (out : RegisterMachine) : Prop :=
  match tr with
  | none => NativeEffects r.entered out
  | some es =>
    ∃ (d₁ : Delivery) (k x y : RegisterMachine) (h : Service b i d₁ place x),
      Arrived r place b i d₁ a.tick a.f a.cpu k x ∧
      NativeEffects r.entered x ∧ ChildRun h es y ∧ ChildReport h es y ∧ NativeEffects y out

theorem Logged.effects (log : Logged a tr out final rest) : DirectEffects a tr out := by
  cases log with
  | drop path => exact path.final.effects
  | handle arr h station done =>
    obtain ⟨_,path,ret⟩ := done.native
    exact ⟨_,_,_,_,h,arr,station.frame.here.effects,done.run,done.report,
      (Runtime.return_control path).trans (ScheduledLocal.control ret)⟩

theorem Logged.concurrent (log : Logged a tr out final rest) :
    ∀ peer : PeerWrite layout ordinary, ∀ e ∈ a.localEvents ++ rest,
      e.Within (fun q => layout.backing q ≠ peer.physical) :=
  fun peer e hit => IDVerify.RISCV64.observation_disjoint (log.inside e hit) peer

end Discv5.OnDatagram.RISCV64
