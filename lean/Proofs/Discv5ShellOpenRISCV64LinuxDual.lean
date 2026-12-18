import Proofs.Discv5ShellOpenRISCV64LinuxOption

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

def prefixOps (ep : UDPEndpoint) : List Operation :=
  if family ep = 6 then [.socket, .setOption] else [.socket]

def beforeBind (s : Machine) (ep : UDPEndpoint) (c : Exchange) : List Receipt :=
  (prefixOps ep).map (record s ep c)

def Configured (ep : UDPEndpoint) (c : Exchange) (place : Placement) (s : Machine) (rf : Registers) : Prop :=
  (∃ h, c.replies.socket = .ok h) ∧ (family ep = 6 → c.replies.dual = .ok ()) ∧
    ∃ u, Cursor ep c place s rf u 53 (initialized ep) (beforeBind s ep c) 53 ∧
      u.registers .s4 = (allocated c.replies).fd

theorem dualResult (e : Entry place ep s) (known : agrees s rf) (env : Available ep owner resources c)
    {h : Socket} (got : c.replies.socket = .ok h) (ipv6 : family ep = 6)
    (p : Cursor ep c place s rf state 42 (initialized ep) [record s ep c .socket] 42)
    (fd : state.registers .s4 = (allocated c.replies).fd) :
    Done ep c place s rf ∨ Configured ep c place s rf := by
  obtain ⟨_, a, handle, raw⟩ := optionCall e p fd
  obtain ⟨mid, b, actual, keep⟩ := setOptionBranch e a raw
  have valid := env.ready.dual
  have resultReg := actual.trans raw
  cases reply : c.replies.dual with
  | error code =>
    rw [reply] at valid
    simp only [returned, reply, result] at b resultReg
    rw [if_pos (errorCase (err := code) valid).1] at b
    have exit := cleanup e known b (keep.trans handle) (errorWord code) resultReg (by decide)
    left
    unfold Done nativeTrace schedule reference
    simp only [got, afterAcquire, ipv6, reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte,
      acquire, setFamily, rollback, dropStartup, issue, Bool.false_and]
    exact exit
  | ok val =>
    cases val
    simp only [returned, reply, result] at b
    refine .inr ⟨⟨h, got⟩, fun _ => reply, mid, ?_, keep.trans handle⟩
    unfold beforeBind prefixOps
    rw [if_pos ipv6]
    exact b

theorem configure (e : Entry place ep s) (known : agrees s rf) (env : Available ep owner resources c) :
    Done ep c place s rf ∨ Configured ep c place s rf := by
  cases got : c.replies.socket with
  | error err => exact .inl (denied e known env got)
  | ok sock =>
    obtain ⟨mid, p, fd⟩ := familyBranch e known env got
    by_cases ipv6 : family ep = 6
    · rw [if_pos ipv6] at p
      exact dualResult e known env got ipv6 p fd
    · rw [if_neg ipv6] at p
      refine .inr ⟨⟨sock, got⟩, fun yes => (ipv6 yes).elim, mid, ?_, fd⟩
      unfold beforeBind prefixOps
      rw [if_neg ipv6]
      exact p.loosen (by decide)

theorem configuredResult (config : Configured ep c place s rf) :
    (reference .linux ep c.replies).output =
      (bindSocket .linux ep c.replies (allocated c.replies)).output ∧
    nativeTrace generic (scratch s) ep c = beforeBind s ep c ++
      (.bind :: afterBind c.replies : List Operation).map (record s ep c) := by
  obtain ⟨⟨h, got⟩, dual, _⟩ := config
  unfold reference nativeTrace beforeBind schedule record
  by_cases v6 : family ep = 6
  · simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, got, acquire, issue, setFamily, v6,
      dual v6, setMode, allocated, afterAcquire, prefixOps, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, and_self]
  · simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, got, acquire, issue, setFamily, v6,
      setMode, allocated, afterAcquire, prefixOps, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, and_self]

def throughBind (s : Machine) (ep : UDPEndpoint) (c : Exchange) :=
  beforeBind s ep c ++ [record s ep c .bind]

end Discv5.ShellOpen.RISCV64.Linux
