import ImportedProofs.Discv5ChallengeNew.RISCV64.FindDeployment

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}

theorem find_stack_aligned (entry : Entry layout ordinary p linked s initial)
    (sp : stackPointer m = frame s) :
    (stackPointer m).toNat % 16 = 0 ∧ 112 ≤ (stackPointer m).toNat := by
  have depth := entry.stackDepth
  have align := entry.stackAligned
  have shift : frame s = s.reg 2 - 112#64 := by
    change s.reg 2 + (-112#64) = s.reg 2 - 112#64
    rw [BitVec.sub_eq_add_neg]
  rw [sp, shift, BitVec.toNat_sub_of_le (show (112#64).toNat ≤ (s.reg 2).toNat by
    change 112 ≤ (s.reg 2).toNat; omega), show (112#64).toNat = 112 from rfl]
  omega

theorem find_inputs {a : Addr}
    (ptr : Discv5.NodeFind.RISCV64.scratch m = s.reg 10)
    (sender : needle m = s.reg 10 + 176#64) (root : statePointer p m = cpuRoot s)
    (input : InputCode (lookupBase linked) a ∨ InputData p m a) :
    InLoans (readLoans linked s) a := by
  rcases input with (caller | child) | (ctx | tableByte | senderByte)
  · exact ⟨_, by simp [readLoans, codeLoans, lookupBase], caller⟩
  · exact ⟨_, by simp [readLoans, codeLoans, lookupBase], child⟩
  · refine ⟨rootLoan s, by simp [readLoans, dataLoans], ?_⟩
    simpa [contextLoan, Discv5.NodeFind.RISCV64.context, ptr, rootLoan] using ctx
  · refine ⟨nodeTable s, by simp [readLoans, dataLoans], ?_⟩
    simpa [tableLoan, table, root, nodeTable, cpuTable, Discv5.NodeFind.nodesOffset] using tableByte
  · refine ⟨senderLoan s, by simp [readLoans, dataLoans], ?_⟩
    simpa [needleLoan, sender, senderLoan, Discv5.NodeFind.identifierSize] using senderByte

theorem lookup_link_loan (linked : LinkedImage) (s : CPU) (i : Nat) (within : i < 4) :
    InLoans (readLoans linked s) (resumePC linked 6 + BitVec.ofNat 64 i) := by
  have address : resumePC linked 6 = wrappedAddress linked + 172#64 := by cases linked <;> rfl
  rw [address, BitVec.add_assoc, show 172#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (172 + i) by
    rw [BitVec.ofNat_add]]
  exact loanAt (r := ⟨wrappedAddress linked, 220⟩) (by simp [readLoans, codeLoans])
    (code_geometry linked).1 (i := 172 + i) (by change 172 + i < 220; omega)

theorem find_admission (entry : Entry layout ordinary p linked s initial)
    (platform : FindPlatform linked s p initial ordinary) (images : FindImages linked s)
    (state : VirtualState layout m current) (resources : StageResources linked s current)
    (system : SystemRegistersAgree initial m) (ram : RAMFrame ordinary initial m)
    (args : FindArgs linked s current) :
    FindContext layout ordinary p m (lookupBase linked) ∧
    stackPointer m = frame s ∧ resultAddress p m = ((selected s).map (cpuNode s)).getD 0#64 := by
  have reg2 := state.regs.gprs 2
  have reg10 := state.regs.gprs 10
  have reg11 := state.regs.gprs 11
  have reg1 := state.regs.gprs 1
  change (m.regs.get? .x2).map id = some (current.reg 2#5) at reg2
  change (m.regs.get? .x10).map id = some (current.reg 10#5) at reg10
  change (m.regs.get? .x11).map id = some (current.reg 11#5) at reg11
  change (m.regs.get? .x1).map id = some (current.reg 1#5) at reg1
  simp only [Option.map_id, id_eq] at reg2 reg10 reg11 reg1
  rw [show current.reg 2#5 = frame s from args.sp] at reg2
  rw [show current.reg 10#5 = s.reg 10 from args.context] at reg10
  rw [show current.reg 11#5 = s.reg 10 + 176#64 from args.needle] at reg11
  rw [show current.reg 1#5 = resumePC linked 6 from args.returnPC] at reg1
  have sp : stackPointer m = frame s := by simp [stackPointer, reg2]
  have ptr : Discv5.NodeFind.RISCV64.scratch m = s.reg 10 := by simp [Discv5.NodeFind.RISCV64.scratch, reg10]
  have sender : needle m = s.reg 10 + 176#64 := by simp [needle, reg11]
  have back : link m = resumePC linked 6 := by simp [link, reg1]
  have root := find_state_pointer entry state resources ptr
  obtain ⟨aligned, valid, childValid, below, apart, linkEven, after, _⟩ := find_layout linked
  obtain ⟨body, child⟩ := find_loaded entry images state resources
  obtain ⟨spAlign, spDepth⟩ := find_stack_aligned entry sp
  have stackLoan := find_stack_from_caller entry.stackDepth sp
  have excl (a : Addr) (h : (stack m).Contains a) : ¬ InLoans (readLoans linked s) a :=
    entry.separated a ⟨wholeStack s, by simp [writeLoans], stackLoan a h⟩
  refine ⟨⟨?_, entry.authority.native _ system, ?_, ?_⟩, sp,
    find_output_projection entry state resources ptr sender⟩
  · refine ⟨state.regs.pc.trans (congrArg some args.pc), aligned, valid, childValid, below, body, child,
      ?_, reg2.trans (congrArg some sp.symm), spAlign, spDepth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      find_saved state, platform.ram _ system ram sp ptr sender root⟩
    · intro a first second
      exact Nat.not_lt_of_ge (apart.trans second.1) first.2
    · intro a held
      exact ⟨fun code => excl a held (find_inputs ptr sender root (.inl code)),
        fun input => excl a held (find_inputs ptr sender root (.inr input))⟩
    · rw [ptr, reg10]
    · rw [sender, reg11]
    · rw [ptr]
      have bound := entry.scratchFits
      omega
    · rw [root]
      exact entry.stateFits
    · rw [needleLoan, sender]
      exact entry.inputFits (senderLoan s) (by simp [dataLoans])
    · rw [Discv5.NodeFind.RISCV64.context, ptr]
      exact platform.source
    · rw [back, reg1]
    · rw [back]
      exact linkEven
    · rw [back]
      exact platform.executable
    · rw [back]
      constructor
      · rintro (hit | hit)
        · exact Nat.not_lt_of_ge after hit.2
        · exact Nat.not_lt_of_ge (apart.trans (Nat.le_trans (Nat.le_add_right _ _) after)) hit.2
      · intro i hi hit
        exact excl _ hit (lookup_link_loan linked s i hi)
  · intro w
    rw [← platform.backing]
    exact w.writable
  · rintro w ⟨a, hit, eq⟩
    have seen := entry.observes a (find_protected_from_caller ptr sender root stackLoan hit)
    exact w.apart a seen ((entry.mapping a).symm.trans eq)

end Discv5.ChallengeNew.RISCV64
