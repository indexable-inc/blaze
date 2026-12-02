# blaze-opt: the confined LLVM optimizing-tier helper for crates/blaze-llvm.
# Built against the pinned LLVM 23.1.4 prefix (passed via CMAKE_PREFIX_PATH or LLVM_DIR).
# Statically linked to LLVM components so the shelf binary carries no dynamic LLVM dependency.
#
# Example local configure against the unpacked LLVM 23.1.4 prefix:
#   cmake -S crates/blaze-llvm/helper -B /tmp/blaze-opt-build \
#     -DCMAKE_BUILD_TYPE=Release \
#     -DLLVM_DIR=/Users/andrewgazelka/.blaze/native/sha256-e95fc3b4bd332691ec96b022850b5e5b8684b4a2060c05c31b481c31f0f1a866/lib/cmake/llvm
#   cmake --build /tmp/blaze-opt-build -j

cmake_minimum_required(VERSION 3.20)
project(blaze_opt LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

if(DEFINED LLVM_DIR)
  find_package(LLVM REQUIRED CONFIG NO_DEFAULT_PATH PATHS "${LLVM_DIR}")
else()
  find_package(LLVM REQUIRED CONFIG NO_DEFAULT_PATH PATHS "${CMAKE_PREFIX_PATH}/lib/cmake/llvm")
endif()

if(NOT LLVM_VERSION_MAJOR EQUAL 23)
  message(FATAL_ERROR "blaze-opt: LLVM ${LLVM_VERSION_MAJOR} found; crates/blaze-llvm pins LLVM 23.1.4")
endif()

add_executable(blaze-opt main.cpp)
target_include_directories(blaze-opt PRIVATE ${LLVM_INCLUDE_DIRS})
separate_arguments(LLVM_DEFINITIONS_LIST NATIVE_COMMAND ${LLVM_DEFINITIONS})
target_compile_definitions(blaze-opt PRIVATE ${LLVM_DEFINITIONS_LIST})
# Pinned LLVM is built without RTTI and exceptions; match it.
target_compile_options(blaze-opt PRIVATE -fno-rtti -fno-exceptions -Wall -Wextra)

llvm_map_components_to_libnames(BLAZE_OPT_LLVM_LIBS
  AArch64
  X86
  NVPTX
  AMDGPU
  Core
  Support
  MC
  Target
  TargetParser
  AsmParser
  IRReader
  BitReader
  BitWriter
  Linker
  Passes
  Remarks
  IPO
  ScalarOpts
  TransformUtils
  Analysis
  CodeGen)

target_link_libraries(blaze-opt PRIVATE ${BLAZE_OPT_LLVM_LIBS})

if(APPLE)
  # sandbox_init (libSystem's libsandbox): Seatbelt confinement applied before Hello.
  target_link_libraries(blaze-opt PRIVATE "-lsandbox")
endif()

install(TARGETS blaze-opt RUNTIME DESTINATION bin)
