import ImportedProofs.Discv5ENRDecode.RISCV64.Scope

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

variable {P : Addr → Prop} {tr : Trace} {peers : List (Option (PeerWrite layout ram))}

theorem ZeroRun.inside (run : ZeroRun layout ram linked u m peers out)
    (mapped : ∃ p, ZeroMap layout p (zeroAddress linked) u)
    (scope : ∀ a, layout.observed a → P a) :
    (Trace.zero (zeroTrace linked u)).inside linked P := by
  obtain ⟨_, _, _, view, _, safe, _⟩ := run
  obtain ⟨_, g⟩ := mapped
  intro ev member
  have h := safe ev member
  refine ⟨fun a ha i hi => scope _ (g.text _ (h.2.1 a ha i hi).1), ?_⟩
  intro addr hit
  have write := (h.2.2 addr hit).1
  rw [zero_output view] at write
  exact scope _ (g.data _ write)

theorem parse_inside {written : List Addr} {events : List Rlp.Baseline.Event}
    {ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300}
    (safe : Rlp.Baseline.SafeTrace (parseRequest s input ok).call (parsePlace linked s)
      (parseAuth linked s input) written events)
    (mapped : ∀ a, (parsePlace linked s).footprint (parseRequest s input ok).call a → P a) :
    (Trace.parse events).inside linked P := by
  have code (a) (hit : (parseCode linked).Contains a) : P a := mapped a ⟨_, List.mem_cons_self, hit⟩
  have table (a) (hit : (tableRegion s).Contains a) : P a :=
    mapped a ⟨tableRegion s, by change _ ∈ [_, _, inputBuffer s input, tableRegion s]; simp, hit⟩
  have wire (a) (hit : (inputBuffer s input).Contains a) : P a :=
    mapped a ⟨inputBuffer s input, by change _ ∈ [_, _, inputBuffer s input, tableRegion s]; simp, hit⟩
  induction events generalizing written with
  | nil => simp [Trace.inside]
  | cons event rest ih =>
    rw [Rlp.Baseline.SafeTrace] at safe
    obtain ⟨_, fetch, read, write, _, tail⟩ := safe
    intro e mem
    rcases List.mem_cons.mp mem with rfl | next
    · exact ⟨fun a h => code a (fetch a h).2,
        fun a h => Or.elim (read a h).1 (wire a) (table a), fun a h => table a (write a h).1⟩
    · exact ih tail e next

theorem Chain.inside (path : Chain layout ram linked env tick m tr out)
    (scope : ∀ a, layout.observed a → P a) : tr.inside linked P := by
  induction path with
  | scan run => exact run.inside scope
  | zero run geo => exact run.inside geo scope
  | parse run geo => exact parse_inside run.safe (fun a h => scope _ (geo a h))
  | hash _ safe => exact widen scope safe
  | point run | verify run =>
    obtain ⟨_, _, _, _, _, _, _, _, _, first, child, last⟩ := run.run
    exact ⟨first.inside scope, widen scope child.observed, last.inside scope⟩
  | header run code data =>
    intro ev member
    have h := run.safety ev member
    exact ⟨fun g hg i hi => scope _ (code _ ((h.2.1 g hg).1 i hi)),
      fun a b hit => scope _ (data _ (h.2.2 a b hit).1)⟩
  | join _ _ ih jh => exact ⟨ih, jh⟩

theorem Chain.protected (path : Chain layout ram linked env tick m tr out)
    (peer : PeerWrite layout ram) :
    tr.inside linked (fun a => layout.backing a ≠ peer.physical) := path.inside peer.apart

end Discv5.ENRDecode.RISCV64
