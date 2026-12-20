import ImportedProofs.Secp256k1Sign.RecordReadyRISCV64
import ImportedProofs.Secp256k1Sign.RecordByteScheduleRISCV64
import ImportedProofs.Discv5ReseedRISCV64.WholeSchedule

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerWrite applyHistory
  applyHistory_view applyHistory_system applyHistory_frame applyPeer_effects)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (input output result textRegion)
open Discv5.RLPBytes.RISCV64.Scheduled (Authority Interleaved)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000

abbrev Policy (layout : TranslatedMemory) (p : Placement) :=
  Nat → Option (PeerWrite layout p.ordinary)

def ObservedWork (layout : TranslatedMemory) (work : Addr) :=
  ∀ q, (⟨work,2112⟩ : Region).Contains q → layout.observed q

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
  {i : Nat} {e : EntrySet.Entry} {part : Part}

def during (policy : Policy layout p) (tick n : Nat) :=
  (List.range n).map fun j => policy (tick+j)

theorem during_length (policy : Policy layout p) (tick n : Nat) :
    (during policy tick n).length = n := by simp [during]

theorem history_effects (peers : List (Option (PeerWrite layout p.ordinary))) (m : RegisterMachine) :
    NativeEffects m (applyHistory peers m) := by
  induction peers with
  | nil => exact .refl _
  | cons peer tail ih => exact ih.trans (applyPeer_effects _ _)

theorem FieldPosition.authority (pos : FieldPosition state work x sk i e part m s.mem)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work)
    (loan : FieldWindow layout p (bytePC l) state work m) (view : VirtualState layout m s) :
    Authority layout p.ordinary p (bytePC l) m := by
  obtain ⟨src,dst,_,_⟩ := loan.toSpace.field_regions pos.iteration part
  refine ⟨fun _ h => h,?_,?_,?_⟩
  · intro w j fit
    have len : RLPBytes.Image.riscv64Bytes.length ≤ 112 := by decide +kernel
    rw [os.mapping]
    exact w.apart _ (os.observedCode _ (offset_in (field_geometry l .key).1 (by omega)))
  · intro w q hit
    rw [input,pos.ptr,pos.size,(pos.table.part pos.iteration part).1] at hit
    rw [os.mapping]
    exact w.apart _ (os.observed _ (src.contained _ hit))
  · intro w q hit
    rw [output,result,pos.cursor,pos.bytes loan view.ram] at hit
    rw [os.mapping]
    exact w.apart _ (seen _ (dst.contained _ hit))

theorem Ready.history (ready : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (peers : List (Option (PeerWrite layout p.ordinary))) :
    Ready layout p l initial entered s (applyHistory peers m) :=
  ready.move os (applyHistory_view _ ready.view) (applyHistory_system peers m) (applyHistory_frame peers m) rfl

end Discv5.RecordBuild.RISCV64
