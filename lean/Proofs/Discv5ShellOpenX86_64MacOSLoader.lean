import Proofs.Discv5ShellOpenX86_64MacOSCall
import Proofs.Discv5ShellCloseX86_64MacOSCall

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

omit host in
theorem stubMember (s : Cpu) (op : Operation) : stubText s.rip op ∈ loaderText s.rip :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (imported op)))

omit host in
theorem helperMember (s : Cpu) (op : Operation) : helperText s.rip op ∈ loaderText s.rip :=
  List.mem_append_right _ (List.mem_map_of_mem (imported op))

omit host in
theorem resolverMember (s : Cpu) : resolverText s.rip ∈ loaderText s.rip := by
  simp [loaderText]

theorem loaderCode (e : Entry g ep s) {r : Region} (member : r ∈ loaderText s.rip)
    {off width : Nat} (fit : off + width ≤ r.size) :
    FetchWithin s (r.base + BitVec.ofNat 64 off) width := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inr (.inr (.inr ⟨_, member, offset_in (e.loaderValid _ (by simp [member])) (by omega)⟩))

theorem loaderBase (e : Entry g ep s) {r : Region} (member : r ∈ loaderText s.rip)
    (positive : 0 < r.size) : Code s r.base := by
  have inside := loaderCode e member (off := 0) (width := 1) (by omega) 0 (by decide)
  simpa only [BitVec.add_zero] using inside

theorem loaderFetch (e : Entry g ep s) (fr : Frame s t) {r : Region} (member : r ∈ loaderText s.rip)
    {bs : List UInt8} (loaded : Loaded s.mem r.base bs)
    (off width : Nat) (size : bs.length = r.size) (fit : off + width ≤ r.size)
    (pc : t.rip = r.base + BitVec.ofNat 64 off) :
    fetch t width = (bs.drop off).take width := by
  unfold fetch
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]; omega
  · intro j hj hk
    have below : j < width := by simpa using hj
    have area := loaderCode e member fit j below
    simp only [List.getElem_map,List.getElem_range,List.getElem_take,List.getElem_drop]
    rw [pc, fr _ (e.codeApart _ area), BitVec.add_assoc, ← BitVec.ofNat_add,
      loaded _ (by omega),getElem!_pos bs _ (by omega)]

theorem loaderStep (e : Entry g ep s) (fr : Frame s t) {r : Region} (member : r ∈ loaderText s.rip)
    {bs : List UInt8} (loaded : Loaded s.mem r.base bs) (off : Nat)
    (ins : Instr) (size : bs.length = r.size) (fit : off + ins.len ≤ r.size) (pos : 0 < ins.len)
    (encoding : decode ((bs.drop off).take ins.len) = some ins)
    (pc : t.rip = r.base + BitVec.ofNat 64 off) (live : t.ms = none) (eval : step ins t = u)
    (form : LoaderInstruction ins := by constructor) :
    LoaderRun (continuation s) [ins.len] t [.loader (loaderAccess t ins)] u := by
  have away : t.rip ≠ continuation s := by
    intro wrong
    apply e.returnOutside
    rw [← wrong,pc]
    simpa only [BitVec.add_zero] using loaderCode e member fit 0 pos
  exact .next ins form live away (by rw [loaderFetch e fr member loaded off ins.len size fit pc,encoding])
    eval (.done _)

omit host in
theorem LoaderRun.append {stop ns ks trace more}
    (left : LoaderRun stop ns s trace t) (right : LoaderRun stop ks t more u) :
    LoaderRun stop (ns ++ ks) s (trace ++ more) u := by
  induction left with
  | done => exact right
  | next ins form live running dec eval _ ih => exact .next ins form live running dec eval (ih right)

end Discv5.ShellOpen.X86_64.MacOS
