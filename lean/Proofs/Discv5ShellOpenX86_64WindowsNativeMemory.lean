import Proofs.Discv5ShellOpenWindows
import Proofs.Discv5ShellOpenX86_64WindowsDispatch

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

theorem request_inside (e : Entry g ep s) (c : Exchange) (op : Operation)
    {a : Address} {byte : UInt8}
    (hit : (a, byte) ∈ writes c (request (scratch s) ep (allocated c.replies) op)) :
    (workArea s).Contains a := by
  have allowed := writesInside _ _ hit
  cases op <;> simp only [request, Writable] at allowed <;> try contradiction
  · obtain ⟨i, rfl⟩ := allowed
    exact workspace e (off := 184) (width := 408) (by decide) i.val i.isLt
  · obtain ⟨i, rfl⟩ := allowed
    exact workspace e (off := 180) (width := 4) (by decide) i.val i.isLt
  · rcases allowed with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact workspace e (off := 48) (width := 128) (by decide) i.val i.isLt
    · exact workspace e (off := 176) (width := 4) (by decide) i.val i.isLt

theorem edits_confined (m : Mem) (xs : List (Address × UInt8))
    (inside : ∀ a byte, (a, byte) ∈ xs → (workArea s).Contains a) :
    Confined s m (applyWrites m xs) := by
  induction xs generalizing m with
  | nil => exact fun _ _ => rfl
  | cons item tail ih =>
    have rest := ih (m.write item.1 item.2.toBitVec) (fun a b h => inside a b (List.mem_cons_of_mem _ h))
    refine Confined.trans ?_ rest
    intro a away
    have ne : a ≠ item.1 := fun same => away (same.symm ▸ inside item.1 item.2 List.mem_cons_self)
    simp [Mem.read, Mem.write, Ne.symm ne]

theorem home_confined (e : Entry g ep s) (m : Mem) (regs : Completion) :
    Confined s m (regs.writeHome (s.regs.rsp - 656) m) := by
  unfold Discv5.ShellNow.X86_64.Windows.Completion.writeHome
  generalize regs.homeWrites = xs
  have origin : s.regs.rsp - 656 + 8 = localBase s := by
    rw [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  rw [origin]
  induction xs generalizing m with
  | nil => exact fun _ _ => rfl
  | cons item tail ih =>
    let ptr := localBase s + BitVec.ofNat 64 item.1.val
    have inside : (workArea s).Contains ptr := by
      simpa only [BitVec.add_zero] using workspace e (off := 0) (width := 32) (by decide) item.1.val item.1.isLt
    refine Confined.trans ?_ (ih (m.write ptr item.2))
    intro a away
    have ne : a ≠ ptr := fun same => away (same.symm ▸ inside)
    simp [Mem.read, Mem.write, Ne.symm ne]

theorem request_access (e : Entry g ep s) (c : Exchange) (op : Operation) :
    CallWithin s (s.regs.rsp - 656) (request (scratch s) ep (allocated c.replies) op) := by
  cases op with
  | startup => exact stackWrite e 184 408 (by decide)
  | setOption =>
    refine ⟨stackRead e 180 4 (by decide), ?_⟩
    have fifth : s.regs.rsp - 656 + 40 = localBase s + BitVec.ofNat 64 32 := by
      simp only [localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [fifth]
    exact stackRead e 32 4 (by decide)
  | ioctl => exact ⟨stackRead e 180 4 (by decide), stackWrite e 180 4 (by decide)⟩
  | bind =>
    change ReadsSpan s _ (BitVec.ofNat 32 (bindBytes .windows ep).length).toNat
    apply stackRead e 48
    rw [bindExtent]
    split <;> decide
  | name => exact ⟨stackWrite e 48 128 (by decide), stackRead e 176 4 (by decide), stackWrite e 176 4 (by decide)⟩
  | socket | lastError | close | cleanup => trivial

end Discv5.ShellOpen.X86_64.Windows
