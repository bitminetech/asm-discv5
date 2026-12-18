import Proofs.Discv5ShellOpenARM64LinuxBind

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Exchange}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellEndpoint (Sockaddr)

def NameBytes (s : State) (c : Exchange) : Prop :=
  ∀ addr, c.replies.name = .ok addr → ∀ m : Memory,
    let a := (scratch s).address
    let updated := applyWrites m a (scratch s).length c.writes
    updated.read16 a = addr.family ∧
    updated.read8 (a + 2#64) = addr.portHigh.toBitVec ∧
    updated.read8 (a + 3#64) = addr.portLow.toBitVec ∧
    (addr.family = 2#16 → updated.read32 (a + 4#64) = addr.ipv4 ∧
      updated.read32 (scratch s).length = 16) ∧
    (addr.family = 10#16 → updated.read64 (a + 8#64) = addr.ipv6Low ∧
      updated.read64 (a + 16#64) = addr.ipv6High ∧ updated.read32 (scratch s).length = 28)

def InScratch (s : State) (a : Address) : Prop :=
  ∃ k : Nat, 64 ≤ k ∧ k < 196 ∧ a = localBase s + BitVec.ofNat 64 k

theorem patch_inside (s : State) (c : Exchange) (item : Address × UInt8)
    (hit : item ∈ c.writes.patch ⟨(scratch s).address, (scratch s).length, 0⟩) :
    InScratch s item.1 := by
  obtain ⟨a, b⟩ := item
  obtain ⟨_, within⟩ := writesInside c ⟨(scratch s).address, (scratch s).length, 0⟩ .name hit
  rcases within with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨64 + k.val, by omega, by omega, ?_⟩
    change localBase s + 64#64 + BitVec.ofNat 64 k.val = _
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  · refine ⟨192 + k.val, by omega, by omega, ?_⟩
    change localBase s + 192#64 + BitVec.ofNat 64 k.val = _
    rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem stack_byte (e : Entry ep s) (w : Working s u v)
    (a : Address) (byte : UInt8) (inside : InScratch s a) :
    Working s (u.setMem (u.mem.write8 a byte.toBitVec)) v := by
  obtain ⟨k, after, hi, rfl⟩ := inside
  let p := localBase s + BitVec.ofNat 64 k
  have belongs : (frame s).Contains p := Discv5.Bucket.ARM64.offset_in
    (e.regions (frame s) (by simp [writableRegions])) (by change k < 208; omega)
  have write (a : Address) (ne : a ≠ p) : (u.mem.write8 p byte.toBitVec).cells a = u.mem.cells a := by
    simp [Memory.write8, ne]
  have fr := frame_bytes w.frame p [byte.toBitVec] (by
    intro j fit
    have zero : j = 0 := by change j < 1 at fit; omega
    subst j
    exact ⟨frame s, by simp [writableRegions], by simpa using belongs⟩)
  have saved : Saved s (u.setMem (u.mem.write8 p byte.toBitVec)) := by
    apply saved_after w.saved
    intro i hi'
    apply write
    intro same
    exact saved_not_scratch (s := s) (off := k) (width := 1) hi' after (by omega)
      ⟨0, by decide, by simpa [p] using same⟩
  exact w.stackOnly e fr saved
    (fun a away => write a (fun eq => away (eq.symm ▸ belongs))) rfl rfl rfl rfl rfl

theorem patch_frame (e : Entry ep s) (w : Working s u v)
    (bytes : List (Address × UInt8)) (inside : ∀ pair ∈ bytes, InScratch s pair.1) :
    Working s (u.setMem (bytes.foldl (fun m p => m.write8 p.1 p.2.toBitVec) u.mem)) v := by
  induction bytes generalizing u with
  | nil => exact w
  | cons item tail ih =>
    have step := stack_byte e w item.1 item.2 (inside item (by simp))
    exact ih step (fun pair hit => inside pair (by simp [hit]))

def named (s u : State) (c : Exchange) : State :=
  ((u.setMem (applyWrites u.mem (scratch s).address (scratch s).length c.writes)).writeReg64
    .x0 (returned c.replies .name)).advancePC

theorem nameTrap (p : Path s c t u v 64 n effects) (e : Entry ep s)
    (source : u.readReg64 .x1 = (scratch s).address) (length : u.readReg64 .x2 = (scratch s).length)
    (args : arguments u .name = request generic (scratch s) ep (allocated c.replies) .name) :
    Path s c t (named s u c) v 65 (n+1) (effects ++ [record s ep c .name]) := by
  have fetch := fetches e p.work.frame p.pc p.work.running
    ((syscall_sites _).mpr (by decide))
  have loan : TrapLoan s u .name := by
    unfold TrapLoan
    rw [source, length]
    exact ⟨local_write_loan e p.work.frame (off := 64) (by decide),
      local_read_loan e p.work.frame (off := 192) (by decide),
      local_write_loan e p.work.frame (off := 192) (by decide)⟩
  have step := Replay.trap (c := c) .name fetch (caller_live e p.pc) loan (.done _)
  have ret : resume c .name u = named s u c := by
    unfold resume named
    rw [source, length]
    rfl
  have log : observed c u .name = record s ep c .name := by
    unfold observed record receipt
    rw [args]
  rw [ret, log] at step
  obtain ⟨tr, prior, bound⟩ := p.run
  have w := patch_frame e p.work _ (patch_inside s c)
  exact ⟨w.same rfl p.work.running rfl rfl rfl rfl,
    by change u.pc + 4#64 = _; rw [p.pc]; exact pc_step (by decide),
    _, prior.append step, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

end Discv5.ShellOpen.ARM64.Linux
