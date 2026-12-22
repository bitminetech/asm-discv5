import ImportedProofs.Secp256k1Sign.StepShellRunARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def packetCap : List Instr :=
  [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 48),
   .addSubImm .W64 .SUBS .xzr (.gpr 12) 1280 false,
   .bCond .HI 512]

def packetFit : List Instr :=
  [.addSubImm .W64 .SUB (.gpr 13) .x10 56 false,
   .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0,
   .bCond .HI 500]

def packetV4 : List Instr :=
  [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 24),
   .addSubImm .W64 .SUBS .xzr (.gpr 12) 4 false,
   .bCond .EQ 252]

def packetV6 : List Instr :=
  [.addSubImm .W64 .SUBS .xzr (.gpr 12) 6 false,
   .bCond .EQ 244]

def rejectFamily : List Instr :=
  [.b 476]

def nodeFit : List Instr :=
  [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 16),
   .addSubImm .W64 .SUB (.gpr 13) .x10 24 false,
   .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0,
   .bCond .HI 444]

def nodeDone : List Instr :=
  [.b 204]

def endpointV4 : List Instr :=
  [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 24),
   .addSubImm .W64 .SUBS .xzr (.gpr 12) 4 false,
   .bCond .EQ 12]

def endpointV6 : List Instr :=
  [.addSubImm .W64 .SUBS .xzr (.gpr 12) 6 false,
   .bCond .NE 384]

def portFit : List Instr :=
  [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 16),
   .addSubImm .W64 .SUBS .xzr (.gpr 12) 16 true,
   .bCond .CS 372]

def endpointDone : List Instr :=
  [.b 132]

def keyEmpty : List Instr :=
  [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 16),
   .cbz .W64 false (.gpr 12) 344]

def keyCap : List Instr :=
  [.addSubImm .W64 .SUBS .xzr (.gpr 12) 16 false,
   .bCond .HI 336]

def valueCap : List Instr :=
  [.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 24) 40),
   .addSubImm .W64 .SUBS .xzr (.gpr 13) 64 false,
   .bCond .HI 324]

def valueFit : List Instr :=
  [.addSubImm .W64 .SUB (.gpr 14) .x10 48 false,
   .addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0,
   .bCond .HI 312]

def keySetup : List Instr :=
  [.addSubImm .W64 .ADD .x0 (.gpr 24) 24 false,
   Crypto.X25519.Mul.ARM64.mov .x1 (.gpr 12)]

theorem packetCap_decoded (l : LinkLayout) :
    ((instructions l).drop 40).take 3 = packetCap := rfl

theorem packetFit_decoded (l : LinkLayout) :
    ((instructions l).drop 43).take 3 = packetFit := rfl

theorem packetV4_decoded (l : LinkLayout) :
    ((instructions l).drop 46).take 3 = packetV4 := rfl

theorem packetV6_decoded (l : LinkLayout) :
    ((instructions l).drop 49).take 2 = packetV6 := rfl

theorem rejectFamily_decoded (l : LinkLayout) :
    ((instructions l).drop 51).take 1 = rejectFamily := rfl

theorem nodeFit_decoded (l : LinkLayout) :
    ((instructions l).drop 56).take 4 = nodeFit := rfl

theorem nodeDone_decoded (l : LinkLayout) :
    ((instructions l).drop 60).take 1 = nodeDone := rfl

theorem endpointV4_decoded (l : LinkLayout) :
    ((instructions l).drop 70).take 3 = endpointV4 := rfl

theorem endpointV6_decoded (l : LinkLayout) :
    ((instructions l).drop 73).take 2 = endpointV6 := rfl

theorem portFit_decoded (l : LinkLayout) :
    ((instructions l).drop 75).take 3 = portFit := rfl

theorem endpointDone_decoded (l : LinkLayout) :
    ((instructions l).drop 78).take 1 = endpointDone := rfl

theorem keyEmpty_decoded (l : LinkLayout) :
    ((instructions l).drop 83).take 2 = keyEmpty := rfl

theorem keyCap_decoded (l : LinkLayout) :
    ((instructions l).drop 85).take 2 = keyCap := rfl

theorem valueCap_decoded (l : LinkLayout) :
    ((instructions l).drop 87).take 3 = valueCap := rfl

theorem valueFit_decoded (l : LinkLayout) :
    ((instructions l).drop 90).take 3 = valueFit := rfl

theorem keySetup_decoded (l : LinkLayout) :
    ((instructions l).drop 93).take 2 = keySetup := rfl

end Discv5.Step.ARM64
