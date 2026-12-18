import Proofs.Discv5ShellOpenX86_64MacOSStub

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

theorem auxiliaryMember (s : Cpu) : auxiliary s.regs.rsp ∈ systemWrites s := by
  simp [systemWrites]

theorem tlsMember (s : Cpu) : tlsRegion ∈ systemWrites s := by simp [systemWrites]

theorem systemInside (e : Entry g ep s) {r : Region} (member : r ∈ systemWrites s)
    {j : Nat} (hj : j < r.size) : r.Contains (r.base + BitVec.ofNat 64 j) :=
  offset_in (e.loaderValid _ (List.mem_append_right _ member)) hj

theorem sysWrite {a : Val} (used : SystemWrite s a) : Writes s a := .inr (.inr (.inr used))
theorem sysRead {a : Val} (used : SystemWrite s a) : Reads s a := .inr (.inr (.inr (.inr (.inr used))))

theorem auxiliaryLow (e : Entry g ep s) {j : Nat} (hi : j < 8) :
    (auxiliary s.regs.rsp).Contains (s.regs.rsp - 224 + BitVec.ofNat 64 j) :=
  systemInside e (auxiliaryMember s) (by change j < 16; omega)

theorem auxiliaryHigh (e : Entry g ep s) {j : Nat} (hi : j < 8) :
    (auxiliary s.regs.rsp).Contains (s.regs.rsp - 216 + BitVec.ofNat 64 j) := by
  have pos : s.regs.rsp - 216 = s.regs.rsp - 224 + BitVec.ofNat 64 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [pos, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact systemInside e (auxiliaryMember s) (by change 8 + j < 16; omega)

def SystemFrame (s : Cpu) (m m' : Mem) : Prop :=
  ∀ a, ¬ SystemWrite s a → m'.read a = m.read a

theorem SystemFrame.trans {a b d : Mem} (x : SystemFrame s a b) (y : SystemFrame s b d) :
    SystemFrame s a d := fun p away => (y p away).trans (x p away)

theorem SystemFrame.frame (y : SystemFrame s t.mem u.mem) (x : Frame s t) : Frame s u :=
  fun a away => (y a (fun used => away (sysWrite used))).trans (x a away)

theorem SystemFrame.caller {m m' : Mem} (y : SystemFrame s m m') (e : Entry g ep s)
    {r : Region} (member : r ∈ [MacOS.frame s.regs.rsp,context s,eventRegion s]) {a}
    (hit : r.Contains a) : m'.read a = m.read a := by
  apply y
  rintro ⟨w, mem, inside⟩
  exact e.systemApart _ mem _ member _ inside hit

theorem sysStore (m : Mem) (p x : Val) (width : Nat) (r : Region) (member : r ∈ systemWrites s)
    (inside : ∀ j < width, r.Contains (p + BitVec.ofNat 64 j)) :
    SystemFrame s m (m.writeN p x width) :=
  fun _ away => writeN_outside _ _ _ _ _ (fun i hi eq => away ⟨_,member,eq.symm ▸ inside i hi⟩)

theorem indexStore (e : Entry g ep s) (m : Mem) (x : Val) :
    SystemFrame s m (m.writeSize .q (s.regs.rsp - 216) x) :=
  sysStore m _ x 8 _ (auxiliaryMember s) (fun _ hi => auxiliaryHigh e hi)

theorem cookieStore (e : Entry g ep s) (m : Mem) (x : Val) :
    SystemFrame s m (m.writeSize .q (s.regs.rsp - 224) x) :=
  sysStore m _ x 8 _ (auxiliaryMember s) (fun _ hi => auxiliaryLow e hi)

theorem bindStore (e : Entry g ep s) (m : Mem) (op : Operation) :
    SystemFrame s m (m.writeSize .q (pointer s.rip op) (host.exportPC op)) :=
  sysStore m _ _ 8 _ (slotMember s op) (fun _ hi => slotInside e op hi)

end Discv5.ShellOpen.X86_64.MacOS
