import ImportedProofs.Discv5OnHandshake.RISCV64RecordHelpers

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.Reference (ByteList)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)

set_option maxRecDepth 38000
set_option maxHeartbeats 3600000

variable {s t u v : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}
  {groups : List (List Access)} {i n : Nat} {stop base : Addr} {es : List Access}
  {peers : List (Option (PeerWrite layout ram))}

open Discv5.RLPDecode.RISCV64User (BatchLocalPath)

theorem ScanRun.retired {script : List Segment}
    (run : ScanRun layout ram linked m peers script out) (idle : Quiet peers)
    (safe : ∀ x ∈ script, x.inside linked (· ≠ stop)) : Retired stop m (ticks script) out := by
  induction run with
  | idle => exact .nil
  | parent time path =>
    have run := path.retired idle (safe _ List.mem_cons_self)
    rw [time] at run
    exact run
  | load time _ path =>
    have granted := safe _ List.mem_cons_self
    rw [show ticks [.load _ _] = _ from time.symm]
    exact retired_load path.1 idle (fun e he => (granted e he).1)
  | move time path =>
    obtain ⟨_,_,entry,_,_,_,_,_,_,_,steps⟩ := path
    rw [show ticks [.move _ _ _] = _ from time.symm]
    exact retired_move entry (.refl _) steps idle (safe _ List.mem_cons_self)
  | append _ _ a b =>
    rw [ticks_append]
    exact (a idle.split.1 (fun x hx => safe x (List.mem_append_left _ hx))).append
      (b idle.split.2 (fun x hx => safe x (List.mem_append_right _ hx)))

private theorem parse_steps {history asts} {events : List Rlp.Baseline.Event}
    (path : BatchLocalPath layout ram m s history asts events out u)
    (idle : ∀ b ∈ history, b = [])
    (safe : ∀ e ∈ events, ∀ a ∈ e.fetched, a ≠ stop) :
    Retired stop m events.length out := by
  induction path with
  | nil => exact .nil
  | @cons _ _ _ s _ op batch _ _ _ _ view _ step _ _ ih =>
    obtain rfl := idle batch List.mem_cons_self
    refine .cons ?_ step (ih (fun b hb => idle b (List.mem_cons_of_mem _ hb))
      (fun e he => safe e (List.mem_cons_of_mem _ he)))
    intro bad
    have eq : s.pc = stop := Option.some.inj (view.regs.pc.symm.trans bad)
    refine safe _ List.mem_cons_self s.pc ?_ eq
    apply List.mem_map.mpr
    refine ⟨0,List.mem_range.mpr ?_,BitVec.add_zero _⟩
    unfold fetchFootprint
    split <;> decide

theorem ParseRun.retired {ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300}
    (run : ParseRun layout ram linked s input ok m t peers out u)
    (idle : Quiet peers) (safe : (Trace.parse (parseTrace linked s input)).inside linked (· ≠ stop)) :
    Retired stop m (parseTrace linked s input).length out := by
  obtain ⟨_,path,_⟩ := run.native
  refine parse_steps path ?_ (fun e he => (safe e he).1)
  intro b mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  rw [idle x hx]
  rfl

end Discv5.ENRDecode.RISCV64
