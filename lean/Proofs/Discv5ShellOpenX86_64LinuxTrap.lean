import Proofs.Discv5ShellOpenLinux
import Proofs.Discv5ShellOpenX86_64LinuxWorkspace

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Operation → Val} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellReceive.X86_64.Linux (fetch)

abbrev record (s : Cpu) (ep : UDPEndpoint) (c : Exchange) (op : Operation) :=
  receipt amd64 (scratch s) ep (allocated c.replies) c op

theorem nativeArea (e : Entry g ep s) (c : Exchange) (op : Operation) :
    CallWithin s (request amd64 (scratch s) ep (allocated c.replies) op) := by
  cases op with
  | socket | close => trivial
  | setOption => exact stackRead e 132 4 (by decide)
  | bind =>
    change ReadsSpan s (localBase s) (BitVec.ofNat 64 (bindBytes .linux ep).length).toNat
    have size : (bindBytes .linux ep).length ≤ 28 := by rw [bindExtent]; split <;> decide
    have ok := stackRead e 0 (BitVec.ofNat 64 (bindBytes .linux ep).length).toNat
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at ok
    exact ok
  | name =>
    have area := stackWrite e 0 128 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at area
    exact ⟨area, stackRead e 128 4 (by decide), stackWrite e 128 4 (by decide)⟩

theorem Path.trap (p : Path ep s c flags t v i n log) (e : Entry g ep s)
    (op : Operation) (j : Slot)
    (args : arguments t op = request amd64 (scratch s) ep (allocated c.replies) op)
    (mem : Confined s t.mem (resume c flags op t).mem := by intro a _; rfl)
    (bytes : bytesAt i = [0x0f, 0x05] := by rfl)
    (width : widths[i.val]! = 2 := by rfl)
    (site : offsets[i.val]! = trapOffset op := by rfl)
    (offset : offsets[i.val]! + 2 = offsets[j.val]! := by rfl)
    (succ : i.val + 1 = j.val := by rfl) (native : syscall i.val = true := by rfl) :
    Path ep s c flags (resume c flags op t) v j (n + 1) (log ++ [record s ep c op]) := by
  obtain ⟨trace, replay, bound, safe, guide⟩ := p.body
  have actual := actual_fetch e p.work.frame i p.pc
  rw [width, bytes] at actual
  have live : t.rip ≠ continuation s := fun eq =>
    e.returnOutside (.inl ((p.pc.symm.trans eq) ▸ inText e.codeValid i))
  have code := parent_fetch_within e p.pc (slot_bounds i)
  rw [width] at code
  have loan := nativeArea e c op
  rw [← args] at loan
  have grant : (Observation.trap t.rip (arguments t op)).Within s := ⟨code, loan⟩
  have effect : observed c t op = record s ep c op := by unfold observed record receipt; rw [args]
  have one := Replay.trap (base := s.rip) (originalSP := s.regs.rsp) (c := c) (flags := flags)
    op p.work.live live (by rw [p.pc, pcAt, site]) actual (.done _)
  rw [effect] at one
  refine ⟨p.work.confined e p.work.live rfl rfl rfl rfl mem, p.stride j 2 offset,
    _, replay.append one, ?_, safe.append (.single grant), ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · rw [p.pc, args]
    exact guide.append (.trap i (record s ep c op) native (succ ▸ .done _))

end Discv5.ShellOpen.X86_64.Linux
