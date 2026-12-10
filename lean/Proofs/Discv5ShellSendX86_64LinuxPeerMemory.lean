import Requirements.Discv5ShellSendX86_64Linux
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4000

theorem patch_outside (m : Mem) (a p : Val) (byte : BitVec 8) (outside : p ≠ a) :
    (patchMemory m a byte).read p = m.read p := by
  cases m with
  | mk cells =>
    induction cells with
    | nil => simp [patchMemory, Mem.read, outside.symm]
    | cons head cells ih =>
      obtain ⟨q, v⟩ := head
      by_cases h : q = p
      · subst q
        simp [patchMemory, Mem.read, outside]
      · simpa [patchMemory, Mem.read, h] using ih

theorem patch_readN (m : Mem) (a p : Val) (byte : BitVec 8) (n : Nat)
    (outside : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    (patchMemory m a byte).readN p n = m.readN p n := by
  apply Mem.readN_congr
  intro i fits
  exact patch_outside _ _ _ _ (outside i fits).symm

theorem patch_writeN (m : Mem) (a p v : Val) (byte : BitVec 8) (n : Nat)
    (outside : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    (patchMemory m a byte).writeN p v n = patchMemory (m.writeN p v n) a byte := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    have head : a ≠ p := by simpa using outside 0 (by omega)
    have rest (i : Nat) (hi : i < n) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact outside (1+i) (by omega)
    have commute : (patchMemory m a byte).write p (v.setWidth 8) =
        patchMemory (m.write p (v.setWidth 8)) a byte := by
      simp [patchMemory, Mem.write, head.symm]
    simp only [Mem.writeN, commute]
    exact ih _ _ _ rest

theorem patch_readBytes (m : Mem) (a p : Val) (byte : BitVec 8) (n : Nat)
    (outside : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    readBytes (patchMemory m a byte) p n = readBytes m p n := by
  apply List.map_congr_left
  intro i member
  rw [patch_outside _ _ _ _ (outside i (List.mem_range.mp member)).symm]

theorem patch_fetch {g : Discv5.Zero.X86_64.Grants} {initial s : Cpu} {action : Action} {a : Val} {byte : BitVec 8}
    {w : Nat} (peer : Peer g initial action a)
    (inside : ∀ j < w, (text initial.rip).Contains (s.rip + BitVec.ofNat 64 j)) :
    fetch (patch s a byte) w = fetch s w := by
  apply List.map_congr_left
  intro i member
  have other : s.rip + BitVec.ofNat 64 i ≠ a :=
    fun same => peer.1 (same ▸ inside i (List.mem_range.mp member))
  exact congrArg (fun b => UInt8.ofBitVec b.toNat) (patch_outside _ _ _ _ other)

theorem patch_child_fetch {g : Discv5.Zero.X86_64.Grants} {initial s : Cpu} {action : Action}
    {a : Val} {byte : BitVec 8} (peer : Peer g initial action a)
    (valid : (childText initial.rip).Valid) :
    Discv5.ShellSockaddr.X86_64.fetch .linux (childBase initial.rip) (patch s a byte) =
    Discv5.ShellSockaddr.X86_64.fetch .linux (childBase initial.rip) s := by
  have same : Discv5.ShellSockaddr.X86_64.memoryImage .linux (childBase initial.rip) (patchMemory s.mem a byte) =
      Discv5.ShellSockaddr.X86_64.memoryImage .linux (childBase initial.rip) s.mem := by
    apply List.map_congr_left
    intro i member
    have index : i < (childText initial.rip).size := List.mem_range.mp member
    have inside := Discv5.Bucket.X86_64.offset_in valid index
    exact congrArg UInt8.ofBitVec (patch_outside _ _ _ _ (fun eq => peer.2.1 (eq ▸ inside)))
  simp only [Discv5.ShellSockaddr.X86_64.fetch, patch, same]

end Discv5.ShellSend.X86_64.Linux
