import Proofs.Discv5ShellOpenRISCV64LinuxErrors

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {resources : ResourceState}

theorem denied (e : Entry place ep s) (known : agrees s rf) (env : Available ep owner resources c)
    {code : UInt32} (reply : c.replies.socket = .error code) : Done ep c place s rf := by
  obtain ⟨_, p35, raw⟩ := socketCall e c known
  obtain ⟨s85, p85, value, _⟩ := socketBranch e p35 raw
  have valid := env.ready.socket
  have actual := value.trans raw
  rw [reply] at valid
  simp only [returned, reply, result] at actual p85
  change s85.registers .a0 = -errorWord code at actual
  rw [if_pos (errorCase (err := code) valid).1] at p85
  obtain ⟨s86, p86, r86, _⟩ := p85.advance e 86
    (by change pc s + 246#64 + 4#64 = pc s + 250#64; rw [BitVec.add_assoc]; rfl)
  have err : s86.registers .s5 = errorWord code := by
    rw [r86]
    change s85.registers .zero - s85.registers .a0 = _
    rw [p85.zero, actual, BitVec.zero_sub, BitVec.neg_neg]
  have completed := report e known p86 _ err (by decide)
  unfold Done nativeTrace schedule reference
  simp only [reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte, acquire, dropStartup, issue]
  exact completed

theorem contextTag
    (p : Cursor ep c place s rf state slot (initialized ep) log bound) :
    WordAt place state.machine ((context s).base + 8#64) (family ep).toBitVec :=
  congrFun p.output Cell.tag

theorem contextGrant (e : Entry place ep s) (p : Cursor ep c place s rf state slot v log bound) :
    LoadGranted s (some (state.registers .s2 + 8#64)) := by
  rw [p.ctx]
  exact readWordGrant e (region := context s) (by simp [readableRegions]) (e.loanAlignment _ (by simp))
    (offset := 8) (by decide) (by change 8 + 8 ≤ 64; decide)

theorem familyBranch (e : Entry place ep s) (known : agrees s rf) (env : Available ep owner resources c)
    {h : Socket} (reply : c.replies.socket = .ok h) :
    ∃ state, Cursor ep c place s rf state (if family ep = 6 then 42 else 53) (initialized ep)
      [record s ep c .socket] 42 ∧ state.registers .s4 = (allocated c.replies).fd := by
  obtain ⟨_, p35, raw⟩ := socketCall e c known
  obtain ⟨s38, p38, value, _⟩ := socketBranch e p35 raw
  have valid := env.ready.socket
  have actual := value.trans raw
  rw [reply] at valid
  simp only [returned, reply, result] at actual p38
  have ok : ¬(-4095#64) ≤ h.fd := Nat.not_le_of_lt (descriptorCase (h := h) (r := resources) valid)
  rw [if_neg ok] at p38
  obtain ⟨s39, p39, r39, _⟩ := p38.advance e 39
    (by change pc s + 110#64 + 2#64 = pc s + 112#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨s40, p40, r40, _⟩ := p39.advance e 40
    (by change pc s + 112#64 + 4#64 = pc s + 116#64; rw [BitVec.add_assoc]; rfl)
    (loads := contextGrant e p39) (shape := p39.ctx)
  obtain ⟨s41, p41, r41, _⟩ := p40.advance e 41
    (by change pc s + 116#64 + 2#64 = pc s + 118#64; rw [BitVec.add_assoc]; rfl)
  have tag : s41.registers .t0 = (family ep).toBitVec := by
    rw [r41, r40]
    change mappedBytes (memoryView place s39.machine) (s39.registers .s2 + 8#64) 8 = _
    rw [p39.ctx]
    exact contextTag p39
  have test : s41.registers .t1 = 6#64 := by
    rw [r41]
    change s40.registers .zero + 6#64 = _
    rw [p40.zero, BitVec.zero_add]
  have same : nextPC (pc s) 41 s41.registers = nextPC (pc s) 41 (control (layout ep s) c.replies 41) := by
    change (if (s41.registers .t0 == s41.registers .t1) == false then _ else _) = _
    rw [tag, test]
    rfl
  have edge : nextPC (pc s) 41 s41.registers = sitePC (pc s) (if family ep = 6 then 42 else 53) := by
    rw [same]
    cases ep with
    | ipv4 _ _ => exact (by change pc s + 118#64 + 34#64 = pc s + 152#64; rw [BitVec.add_assoc]; rfl)
    | ipv6 _ _ => exact (by change pc s + 118#64 + 4#64 = pc s + 122#64; rw [BitVec.add_assoc]; rfl)
  obtain ⟨_, after, regs, _⟩ := p41.advance e _ edge (publicEdge := same)
  refine ⟨_, after, ?_⟩
  rw [regs, r41, r40, r39]
  change s38.registers .zero + s38.registers .a0 = _
  rw [p38.zero, actual, BitVec.zero_add, allocated, reply]

end Discv5.ShellOpen.RISCV64.Linux
