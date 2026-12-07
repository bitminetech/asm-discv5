import Proofs.Discv5ENRTextDecodeRISCV64PhaseRegisters
import Proofs.Discv5ENRTextDecodeRISCV64PadPlatform

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stackPointer)

structure PublicInputs where
  base : Address
  input : Address
  data : Address
  output : Address
  sp : Address
  continuation : Address
  capacity : Nat
  bytes : List (BitVec 8)

def PublicInputs.ofCall (p : Placement) (s : Machine) (base input output link : Address) : PublicInputs :=
  ⟨base,input,textOffset p s input + input,output,stackPointer s,link,
    (capacityWord p s output).toNat,textBytes p s input⟩

def spillsTrace (pub : PublicInputs) : List PublicAccess :=
  [pcEvent pub.base 0] ++ (List.range 13).map (fun i =>
    dataWriteEvent pub.base (2 + 2 * i) (pub.sp-112#64 + BitVec.ofNat 64 (8 * i)) 8)

def epilogueTrace (pub : PublicInputs) : List PublicAccess :=
  (List.range 13).map (fun i =>
    dataReadEvent pub.base (326 + 2 * i) (pub.sp-112#64 + BitVec.ofNat 64 (8 * i)) 8) ++
      pcEvents pub.base [352,354]

def inputHeaderTrace (pub : PublicInputs) : List PublicAccess :=
  ingressTrace pub.base pub.input

def prefixChecks (bytes : List (BitVec 8)) : Nat :=
  if bytes[0]? ≠ some (expectedPrefix 0) then 1
  else if bytes[1]? ≠ some (expectedPrefix 1) then 2
  else if bytes[2]? ≠ some (expectedPrefix 2) then 3
  else 4

def publicPrefix (bytes : List (BitVec 8)) : Prop :=
  ∀ i < 4, bytes[i]? = some (expectedPrefix i)

local instance (bytes : List (BitVec 8)) : Decidable (publicPrefix bytes) := Classical.propDecidable _

def envelopeTrace (pub : PublicInputs) : List PublicAccess :=
  inputHeaderTrace pub ++
    if pub.bytes.length < 4 then []
    else descriptorTrace pub.base pub.input ++ checkedPrefixTrace pub.base pub.data (prefixChecks pub.bytes) ++
      if publicPrefix pub.bytes then bodyCheckTrace pub.base ++
        if (pub.bytes.length - 4) % 4 = 1 then [] else [pcEvent pub.base 112]
      else []

def capacityTrace (pub : PublicInputs) (needed : Nat) : List PublicAccess :=
  pcEvents pub.base [432,434,438,180,184] ++ [dataReadEvent pub.base 186 pub.output 8] ++
    pcEvents pub.base [190,192] ++
    if pub.capacity < 24 then []
    else pcEvents pub.base [196,198] ++ if 24 + needed ≤ pub.capacity then pcEvents pub.base [202,204,208,210] else []

def publicationTrace (pub : PublicInputs) : List PublicAccess :=
  metadataTrace pub.base pub.output

def publicPadAllows (pub : PublicInputs) : Bool :=
  let body := pub.bytes.drop 4
  padAllows (BitVec.ofNat 64 body.length) (padByte body)

def publicPadTrace (pub : PublicInputs) : List PublicAccess :=
  let body := pub.bytes.drop 4
  padTrace pub.base (BitVec.ofNat 64 body.length)
    (padTailAddress (pub.data + 4#64) body.length) (padByte body)

def publicBodyTrace (pub : PublicInputs) : List PublicAccess :=
  let body := pub.bytes.drop 4
  if 4 ≤ pub.bytes.length ∧ publicPrefix pub.bytes ∧ (pub.bytes.length - 4) % 4 ≠ 1 then
    validationLoopTrace pub.base (pub.data+4#64) body ++
    match body.mapM alphabet with
    | none => []
    | some digits =>
      publicPadTrace pub ++
        if publicPadAllows pub then
          capacityTrace pub (groups digits).length ++
          if 24 + (groups digits).length ≤ pub.capacity then
            decodeStreamTrace pub.base (pub.data+4#64) (pub.output+24#64) 0 digits ++ publicationTrace pub
          else []
        else []
  else []

def publicTrace (pub : PublicInputs) : List PublicAccess :=
  spillsTrace pub ++ envelopeTrace pub ++ publicBodyTrace pub ++ epilogueTrace pub

end Discv5.ENRTextDecode.RISCV64
