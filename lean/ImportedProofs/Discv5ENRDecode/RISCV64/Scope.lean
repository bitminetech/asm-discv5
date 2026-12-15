import ImportedProofs.Discv5ENRDecode.RISCV64.Trace
import Proofs.Discv5IDVerifyRISCV64HashSafety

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

open Discv5.IDVerify.RISCV64 (observation_within canonical_copy_within)
open Discv5.SendWhoareyou.RISCV64 (zero_region_byte)
variable {P : Addr → Prop} {es : List Access} {src dst : Addr}
  {peers : List (Option (PeerWrite layout ram))}

def Covered (P : Addr → Prop) (es : List Access) := ∀ a ∈ es, a.Within P

def Granules (P : Addr → Prop) (gs : List (Addr × Nat)) :=
  ∀ g ∈ gs, ∀ i < g.2, P (g.1 + BitVec.ofNat 64 i)

def Segment.inside (linked : LinkedImage) (P : Addr → Prop) : Segment → Prop
  | .parent p => Covered P p.obs
  | .move fromAddr toAddr len => Covered P ((moveEvents linked fromAddr toAddr len).flatMap nativeCopyObservation)
  | .load fromAddr len => ∀ ev ∈ loadEvents linked fromAddr len,
      Granules P ev.granules ∧ ∀ a, ev.data = some a → P a

def Trace.inside (linked : LinkedImage) (P : Addr → Prop) : Trace → Prop
  | .scan script => ∀ part ∈ script, part.inside linked P
  | .zero events => ∀ ev ∈ events, Granules P ev.granules ∧ ∀ a, ev.write = some a → P a
  | .parse events => ∀ ev ∈ events, (∀ a ∈ ev.fetched, P a) ∧ (∀ a ∈ ev.reads, P a) ∧ ∀ a ∈ ev.writes, P a
  | .point pre gs post | .verify pre gs post =>
    Covered P pre.obs ∧ Covered P (gs.flatten.flatMap nativeObservation) ∧ Covered P post.obs
  | .hash _ events => Covered P events
  | .header events => ∀ ev ∈ events, Granules P ev.granules ∧ ∀ a byte, ev.write = some (a, byte) → P a
  | .join x y => x.inside linked P ∧ y.inside linked P

theorem widen (scope : ∀ a, layout.observed a → P a) (safe : Covered layout.observed es) :
    Covered P es := fun a ha i hi => scope _ (safe a ha i hi)

theorem NativeLocal.inside (run : NativeLocal layout ram linked m peers es out)
    (scope : ∀ a, layout.observed a → P a) : Covered P es := by
  apply widen scope
  obtain ⟨rows, path⟩ := run
  induction path with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons _ _ _ _ _ grants _ _ _ _ ih =>
    intro a h
    exact (List.mem_append.mp h).elim (fun hit => observation_within (grants a hit)) (ih a)

theorem MoveRun.inside (run : MoveRun layout ram linked src dst n m peers out)
    (scope : ∀ a, layout.observed a → P a) : (Segment.move src dst n).inside linked P := by
  obtain ⟨_, _, _, g, inputFit, outputFit, _⟩ := run
  obtain ⟨valid, aligned⟩ := move_image linked
  exact widen scope (canonical_copy_within (base := copyAddress linked) valid aligned g.text
    (fun _ hi => g.read _ (zero_region_byte inputFit hi))
    (fun _ hi => g.data _ (zero_region_byte outputFit hi)))

theorem LoadRun.inside (run : LoadRun layout ram linked m u n peers out)
    (scope : ∀ a, layout.observed a → P a) : (Segment.load (u.reg 10) n).inside linked P := by
  intro ev member
  have ok := run.2 ev member
  exact ⟨fun g seen i hi => scope _ (ok.2.1 g seen i hi).2,
    fun a hit => scope _ (ok.2.2 a hit).2⟩

theorem ScanRun.inside {script : List Segment} (run : ScanRun layout ram linked m peers script out)
    (scope : ∀ a, layout.observed a → P a) : ∀ a ∈ script, a.inside linked P := by
  induction run with
  | idle => simp
  | parent _ p => rw [List.forall_mem_singleton]; exact p.inside scope
  | load _ _ p => rw [List.forall_mem_singleton]; exact p.inside scope
  | move _ p => rw [List.forall_mem_singleton]; exact p.inside scope
  | append _ _ ih jh => exact fun _ h => (List.mem_append.mp h).elim (ih _) (jh _)

end Discv5.ENRDecode.RISCV64
