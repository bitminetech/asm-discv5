import ImportedProofs.Discv5MessageDecrypt.X86_64.Trace

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128GCMAD.X86_64 (Invocation SamePublic Result childAuthority reject_before_auth
  rejected_public run_open path_of_child)
open Crypto.AES128GCMAE.X86_64 (wrapperOutputCapacity)

theorem child_pair {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    ∃ events outA outB,
      LinkedReplay (Crypto.AES128GCMAD.X86_64.family base) a.authority a.cpu events outA ∧
      LinkedReplay (Crypto.AES128GCMAD.X86_64.family base) b.authority b.cpu events outB ∧
      Result a outA ∧ Result b outB := by
  have guard : (a.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity a.cpu).toNat < 24 + (a.sealed.bytes.size - 16)) ↔
      (b.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity b.cpu).toNat < 24 + (b.sealed.bytes.size - 16)) := by
    rw [same.inputCount, same.capacity]
  by_cases reject : a.sealed.bytes.size < 16 ∨ (wrapperOutputCapacity a.cpu).toNat < 24 + (a.sealed.bytes.size - 16)
  · obtain ⟨outA, runA, resultA⟩ := reject_before_auth a reject
    obtain ⟨outB, runB, resultB⟩ := reject_before_auth b (guard.mp reject)
    rw [← rejected_public same reject] at runB
    exact ⟨_, outA, outB, runA, runB, resultA, resultB⟩
  · have other := fun bad => reject (guard.mpr bad)
    have inputA : 16 ≤ a.sealed.bytes.size := Nat.le_of_not_gt (fun bad => reject (.inl bad))
    have inputB : 16 ≤ b.sealed.bytes.size := Nat.le_of_not_gt (fun bad => other (.inl bad))
    have roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat :=
      Nat.le_of_not_gt (fun bad => reject (.inr bad))
    have roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat :=
      Nat.le_of_not_gt (fun bad => other (.inr bad))
    obtain ⟨outA, _, runA, resultA, _, traceA⟩ := run_open a inputA roomA
    obtain ⟨outB, _, runB, resultB, _, traceB⟩ := run_open b inputB roomB
    rw [← traceA.same_observations same traceB inputA inputB roomA roomB] at runB
    exact ⟨_, outA, outB, runA, runB, resultA, resultB⟩

theorem borrow_child_pair {base gcm : Val} {wc wg : UInt32} {aa ab : Authority}
    {cpuA cpuB : Cpu} {packetA packetB : ByteArray} {hdrA hdrB : Header} {keyA keyB : AES128Key}
    {cap : Nat}
    (a : OpenEntry gcm cpuA packetA hdrA keyA cap) (b : OpenEntry gcm cpuB packetB hdrB keyB cap)
    (maskedA : a.invocation.authority = childAuthority aa a.invocation.scope)
    (maskedB : b.invocation.authority = childAuthority ab b.invocation.scope)
    (same : SamePublic a.invocation b.invocation) :
    ∃ events outA outB,
      LinkedReplay (family base gcm wc wg) aa cpuA events outA ∧
      LinkedReplay (family base gcm wc wg) ab cpuB events outB ∧
      Result a.invocation outA ∧ Result b.invocation outB ∧
      (∀ p, ¬a.invocation.scope.exclusive p → outA.mem.read p = cpuA.mem.read p) ∧
      (∀ p, ¬b.invocation.scope.exclusive p → outB.mem.read p = cpuB.mem.read p) := by
  obtain ⟨events, outA, outB, runA, runB, resA, resB⟩ := child_pair same
  have frameA p (outside : ¬a.invocation.scope.exclusive p) : outA.mem.read p = cpuA.mem.read p := by
    rw [← a.stateAgreement]
    exact runA.keeps_unwritable p (fun writes => outside ((maskedA ▸ writes).2))
  have frameB p (outside : ¬b.invocation.scope.exclusive p) : outB.mem.read p = cpuB.mem.read p := by
    rw [← b.stateAgreement]
    exact runB.keeps_unwritable p (fun writes => outside ((maskedB ▸ writes).2))
  rw [maskedA, a.stateAgreement] at runA
  rw [maskedB, b.stateAgreement] at runB
  exact ⟨events, outA, outB, lift_open (path_of_child runA), lift_open (path_of_child runB),
    resA, resB, frameA, frameB⟩

end Discv5.MessageDecrypt.X86_64
