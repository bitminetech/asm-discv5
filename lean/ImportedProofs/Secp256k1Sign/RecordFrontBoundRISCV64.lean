import ImportedProofs.Secp256k1Sign.RecordTailBoundRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (linkedText)
open Discv5.IDSign.RISCV64 (Nested SignText)
attribute [local irreducible] reference signature wire


open Discv5.IDVerify.RISCV64 (hashSetupSteps)
open Discv5.Hash.RISCV64 (prefixBlock digestArgsBlock restoreBlock hashMessage rawBytes_size)
open Discv5.IDSign.RISCV64 (hashImage Nested)
open Crypto.Keccak256.RISCV64 (initializationCode fullBlocksCode finalBlockCode returnCode body)
open EthLib.Cryptography.Hash.Keccak (RATE_256)

def digestBudget (l : LinkLayout) (n : Nat) :=
  (prefixBlock (hashImage l)).length + 1 + (7*n+2) + (digestArgsBlock (hashImage l)).length + 2 +
    (initializationCode ++ fullBlocksCode body (n / RATE_256) ++
      finalBlockCode body (n % RATE_256) ++ Crypto.Keccak256.RISCV64.returnCode).length + (restoreBlock (hashImage l)).length + 1

theorem HashRun.ticks {events}
    (h : HashRun layout p l state work x s m plan tick u t events) :
    hashTicks (hashImage l) (digestCall l s) = digestBudget l (content x).length := by
  have size : (hashMessage (digestCall l s)).bytes.size = (content x).length :=
    (rawBytes_size _).trans h.size
  simp only [hashTicks,hashSetupSteps,keccakSteps,Crypto.Keccak256.RISCV64.callCode,h.size,size,digestBudget]

theorem prefix_lengths (l : LinkLayout) :
    (entryPrefix l).length = 17 ∧ (listBlock l .content).length = 3 ∧
    (bodyBlock l .content).length = 2 ∧ (slice l 45 5).length = 5 ∧ (slice l 51 3).length = 3 := by
  cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def frontBudget (l : LinkLayout) (x : Input) :=
  1824 + 732 * x.entries.length + digestBudget l (content x).length

theorem Front.bound {sk scope schedule e r out child c}
    (h : Front layout p l initial entered x sk (scope := scope) schedule plan tick e r out child c) :
    e.signTick l tick r ≤ tick + frontBudget l x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,first,enclosed,_,_,hashed,_⟩ := h.ran
  obtain ⟨prefixSize,_,fields⟩ := first.run.bound
  obtain ⟨header,copy⟩ := enclosed.bound
  obtain ⟨e1,l1,b1,h1,s1⟩ := prefix_lengths l
  simp only [FrontEvents.signTick,dispatchTick,hashed.ticks,hashTick,digestTick,appendTick,bodyStartTick,
    headTick,bodyTick,FrontEvents.start,contentTick,sequenceTick,roundTicks,e1,l1,b1,h1,s1,frontBudget]
  omega

end Discv5.RecordBuild.RISCV64
