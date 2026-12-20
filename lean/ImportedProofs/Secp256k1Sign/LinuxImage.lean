import ImportedProofs.Secp256k1Sign.LinuxPart0
import ImportedProofs.Secp256k1Sign.LinuxPart1
import ImportedProofs.Secp256k1Sign.LinuxPart2
import ImportedProofs.Secp256k1Sign.LinuxPart3
import ImportedProofs.Secp256k1Sign.LinuxPart4
import ImportedProofs.Secp256k1Sign.LinuxPart5
import ImportedProofs.Secp256k1Sign.LinuxPart6
import ImportedProofs.Secp256k1Sign.LinuxPart7
import ImportedProofs.Secp256k1Sign.LinuxPart8
import ImportedProofs.Secp256k1Sign.LinuxPart9
import ImportedProofs.Secp256k1Sign.LinuxPart10
import ImportedProofs.Secp256k1Sign.LinuxPart11
import ImportedProofs.Secp256k1Sign.LinuxPart12
import ImportedProofs.Secp256k1Sign.LinuxPart13
import ImportedProofs.Secp256k1Sign.LinuxPart14
import ImportedProofs.Secp256k1Sign.LinuxPart15
import ImportedProofs.Secp256k1Sign.LinuxPart16
import ImportedProofs.Secp256k1Sign.LinuxPart17
import ImportedProofs.Secp256k1Sign.LinuxPart18
import ImportedProofs.Secp256k1Sign.LinuxPart19
import ImportedProofs.Secp256k1Sign.LinuxPart20
import ImportedProofs.Secp256k1Sign.LinuxPart21
import ImportedProofs.Secp256k1Sign.LinuxPart22
import ImportedProofs.Secp256k1Sign.LinuxPart23
import ImportedProofs.Secp256k1Sign.LinuxPart24
import ImportedProofs.Secp256k1Sign.LinuxPart25
import ImportedProofs.Secp256k1Sign.LinuxPart26
import ImportedProofs.Secp256k1Sign.LinuxPart27
import ImportedProofs.Secp256k1Sign.LinuxPart28
import ImportedProofs.Secp256k1Sign.LinuxPart29
import ImportedProofs.Secp256k1Sign.LinuxPart30
import ImportedProofs.Secp256k1Sign.LinuxPart31
import ImportedProofs.Secp256k1Sign.LinuxPart32
import ImportedProofs.Secp256k1Sign.LinuxPart33
import ImportedProofs.Secp256k1Sign.LinuxPart34
import ImportedProofs.Secp256k1Sign.LinuxPart35
import ImportedProofs.Secp256k1Sign.LinuxPart36
import ImportedProofs.Secp256k1Sign.LinuxPart37

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.Secp256k1.SignImage.RISCV64 (instructions)
set_option maxRecDepth 120000
set_option maxHeartbeats 6000000

def indexes := sites0 ++ sites1 ++ sites2 ++ sites3 ++ sites4 ++ sites5 ++ sites6 ++ sites7 ++ sites8 ++ sites9 ++ sites10 ++ sites11 ++ sites12 ++ sites13 ++ sites14 ++ sites15 ++ sites16 ++ sites17 ++ sites18 ++ sites19 ++ sites20 ++ sites21 ++ sites22 ++ sites23 ++ sites24 ++ sites25 ++ sites26 ++ sites27 ++ sites28 ++ sites29 ++ sites30 ++ sites31 ++ sites32 ++ sites33 ++ sites34 ++ sites35 ++ sites36 ++ sites37

theorem covers : List.range instructions.length = indexes := by decide +kernel

theorem decoded (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i < instructions.length) : Certificate m i := by
  have member : i ∈ indexes := covers ▸ List.mem_range.mpr h
  simp only [indexes,List.mem_append,or_assoc] at member
  rcases member with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37
  · exact part0 m profile i h0
  · exact part1 m profile i h1
  · exact part2 m profile i h2
  · exact part3 m profile i h3
  · exact part4 m profile i h4
  · exact part5 m profile i h5
  · exact part6 m profile i h6
  · exact part7 m profile i h7
  · exact part8 m profile i h8
  · exact part9 m profile i h9
  · exact part10 m profile i h10
  · exact part11 m profile i h11
  · exact part12 m profile i h12
  · exact part13 m profile i h13
  · exact part14 m profile i h14
  · exact part15 m profile i h15
  · exact part16 m profile i h16
  · exact part17 m profile i h17
  · exact part18 m profile i h18
  · exact part19 m profile i h19
  · exact part20 m profile i h20
  · exact part21 m profile i h21
  · exact part22 m profile i h22
  · exact part23 m profile i h23
  · exact part24 m profile i h24
  · exact part25 m profile i h25
  · exact part26 m profile i h26
  · exact part27 m profile i h27
  · exact part28 m profile i h28
  · exact part29 m profile i h29
  · exact part30 m profile i h30
  · exact part31 m profile i h31
  · exact part32 m profile i h32
  · exact part33 m profile i h33
  · exact part34 m profile i h34
  · exact part35 m profile i h35
  · exact part36 m profile i h36
  · exact part37 m profile i h37

end Discv5.IDSign.RISCV64.Linux
